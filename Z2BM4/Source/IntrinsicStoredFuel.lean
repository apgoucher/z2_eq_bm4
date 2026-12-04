import Z2BM4.Source.IntrinsicFuelAllocation
import Z2BM4.Source.IntrinsicStoredTransfers

namespace Item1IntrinsicStoredFuel

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicGeometry (World)

open Item1IntrinsicCode (Var Vars)

open Item1IntrinsicDescriptor (Tag row args Param)

open Item1IntrinsicStoredValue (Value Valid)

open Item1IntrinsicDeclarationHistory (Directory)

open Item1IntrinsicDescriptorHeap (NameSource)

open Item1IntrinsicFuelAllocation (Chain)

open Item1IntrinsicStoredTransfers (State appendEnv)

open Item1IntrinsicCopyNames (copyNames)

open Item1RankedReference (copyColumn)

variable {I : Structure sig} {V H : Nat} {src : NameSource I} {table : Directory I} {w w' : World} {a : Tag I} {v : Value I V a}

inductive Funded (w : World) (H : Nat) : {a : Tag I} → Value I V a → Prop where
  | record {a col addr caps} {kids : ∀ {b}, Var caps b → Value I V b} {grade body funded}
      (fits : row a < H) (chain : Chain w H col grade)
      (children : ∀ {b} (x : Var caps b), Funded w H (kids x)) :
      Funded w H (.record (t := a) col addr caps kids grade body funded)

theorem Funded.fits (paid : Funded w H v) : row a < H := by cases paid; assumption

noncomputable def Funded.chain (paid : Funded w H v) : Chain w H v.col v.grade :=
  Classical.choice (show Nonempty (Chain w H v.col v.grade) by cases paid; exact ⟨by assumption⟩)

theorem Funded.child (paid : Funded w H v) {b} (x : Var v.caps b) : Funded w H (v.child x) := by
  cases paid with | record _ _ children => exact children x

abbrev EnvFunded (H : Nat) {ep Γ} (env : Item1IntrinsicStoredValue.Env (V := V) src table w ep Γ) :=
  ∀ {a} (x : Var Γ a), Funded w H (env x).value

theorem Funded.«prefix» (old : Funded w H v) (ok : Valid src table w v) {endCol} (before : v.col < endCol)
    (edges : ∀ {k i j}, j<endCol → isAncestor w.matrix.val.raw k i j=true →
      isAncestor w'.matrix.val.raw k i j=true) : Funded w' H v := by
  induction old with
  | @record a col addr caps kids grade body paid fits chain children ih =>
    exact .record fits
      ⟨chain.mark,fun i j lt => edges (Nat.lt_trans (isAncestor_lt (chain.endEdge j)) before) (chain.ordered i j lt),
        fun i => edges before (chain.endEdge i)⟩
      (fun x => ih x (ok.child x) (Nat.lt_trans (isAncestor_lt (ok.edge x)) before))

theorem Funded.copy (old : Funded w H v) (ok : Valid src table w v) {array : ValidArray}
    (c : ExpansionContext array) (before : v.col<c.lastIndex)
    (edges : ∀ {k i j}, j<c.lastIndex → isAncestor w.matrix.val.raw k i j=true →
      isAncestor w'.matrix.val.raw k (copyColumn c 1 i) (copyColumn c 1 j)=true) :
    Funded w' H (v.rename (copyNames src c) (copyColumn c 1)) := by
  let σ := copyNames src c
  let shift := copyColumn c 1
  induction old with
  | @record a col addr caps kids grade body paid fits chain children ih =>
    let recd := Value.record (t := a) col addr caps kids grade body paid
    apply Funded.record (by rw [σ.rowTag]; exact fits)
      ⟨fun i => shift (chain.mark i),
       fun i j lt => edges (Nat.lt_trans (isAncestor_lt (chain.endEdge j)) before) (chain.ordered i j lt),
       fun i => edges before (chain.endEdge i)⟩
    intro b x
    obtain ⟨a',j,same,idx⟩ := σ.preimage x
    subst b
    obtain rfl : σ.var j=x := Item1IntrinsicCopyNames.Renaming.varEq idx
    change Funded w' H ((recd.rename σ shift).child (recd.rename_caps σ shift ▸ σ.var j))
    exact (recd.rename_child σ shift (show Var recd.caps a' from j)).symm ▸
      ih j (ok.child j) (Nat.lt_trans (isAncestor_lt (ok.edge j)) before)

private theorem appendPaid {ep Γ Δ}
    (l : Item1IntrinsicStoredValue.Env (V := V) src table w ep Γ)
    (r : Item1IntrinsicStoredValue.Env (V := V) src table w ep Δ)
    (left : EnvFunded H l) (right : EnvFunded H r) :
    EnvFunded H (appendEnv (@l) (@r)) := by
  induction Γ with
  | nil => exact right
  | cons a Γ ih =>
    rintro b ⟨(_|i),tag⟩
    · cases tag; exact left .newest
    · exact ih (fun x => l x.weaken) (fun x => left x.weaken) ⟨i,tag⟩

/-- Enter the body actually stored at the issued callee. Its grade is read
from that record. The saved fuel chain is restored at its new active column,
together with the funded arguments and saved captures of that body. -/
theorem call (routing : Item1IntrinsicExpose.Routing) (q : State src V) {t}
    (f : Var q.context t) (p : Param t) (xs : Vars q.context (args t p))
    (paid : EnvFunded H q.env) :
    let out := (Item1IntrinsicStoredTransfers.call routing q f p xs).out
    Nonempty (Chain out.world H out.world.active out.fuel) ∧ EnvFunded H out.env := by
  let target := q.env f
  let g := Item1IntrinsicExpose.callFromEdge routing q.world target.edge target.value.grade
  have before := isAncestor_lt target.edge
  refine ⟨⟨(paid f).chain.transfer before (fun inside link => Item1IntrinsicRepresentatives.preservedEdge g.parents inside link)
    (fun link => g.captured link)⟩,?_⟩
  apply appendPaid
  · intro a x
    let v := q.env (xs.get x)
    exact (paid (xs.get x)).prefix v.valid (isAncestor_lt v.edge)
      (fun hi l => Item1IntrinsicRepresentatives.preservedEdge g.parents hi l)
  · intro a x
    exact ((paid f).child x).prefix (target.valid.child x)
      (Nat.lt_trans (isAncestor_lt (target.valid.edge x)) before)
      (fun hi l => Item1IntrinsicRepresentatives.preservedEdge g.parents hi l)

end Item1IntrinsicStoredFuel
