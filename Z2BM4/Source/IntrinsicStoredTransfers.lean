import Z2BM4.Source.IntrinsicDescriptorMachine
import Z2BM4.Source.IntrinsicRepresentatives
import Z2BM4.Source.IntrinsicStoredLookup
import Z2BM4.Source.IntrinsicUnpack
import Z2BM4.Source.IntrinsicUnpackGeometry

namespace Item1IntrinsicStoredTransfers

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var Vars)

open Item1IntrinsicDescriptor (Tag signature row Param args)

open Item1IntrinsicDescriptorHeap (NameSource Family Token)

open Item1IntrinsicDeclarationHistory (Directory Prefix Declares Ordered renameFamily)

open Item1IntrinsicGeometry (World)

open Item1IntrinsicStoredValue (Value Valid Ref)

open Item1IntrinsicQuantified (kont)

open Item1IntrinsicCopyNames (copyNames)

open Item1IntrinsicRepresentatives (preservedEdge)

variable {I : Structure sig} {V : Nat} {src : NameSource I}

structure State (src : NameSource I) (V : Nat) where
  world : World
  table : Directory I
  history : Prefix src table
  context : List (Tag I)
  pc : (signature I V).Label context
  env : Item1IntrinsicStoredValue.Env (V := V) src table world world.active context
  fuel : Nat
  funded : pc.1 ≤ fuel
  nextAddress : Nat

structure Step (q : State src V) where
  out : State src V
  down : GeneratedStrictDescent out.world.matrix q.world.matrix
  active : q.world.active ≤ out.world.active
  retains : ∀ {i s}, i < q.world.active → q.table i = some s → out.table i = some s

noncomputable def appendEnv {T : Type} {P : T → Type} {Γ Δ : List T}
    (left : ∀ {t}, Var Γ t → P t) (right : ∀ {t}, Var Δ t → P t) :
    ∀ {t}, Var (Γ++Δ) t → P t := by
  induction Γ with
  | nil => exact right
  | cons a Γ ih =>
    rintro t ⟨(_|i),hit⟩
    · cases hit; exact left .newest
    · exact ih (fun x => left x.weaken) ⟨i,hit⟩

noncomputable def call (routing : Item1IntrinsicExpose.Routing) (q : State src V) {t}
    (f : Var q.context t) (p : Param t) (xs : Vars q.context (args t p)) : Step q := by
  let target := q.env f
  let g := Item1IntrinsicExpose.callFromEdge routing q.world target.edge target.value.grade
  let In := Item1IntrinsicStoredValue.Env (V := V) src q.table g.world g.world.active
  let actual : In (args t p) := by
    intro a x
    let v := q.env (xs.get x)
    exact ⟨v.value,v.valid.prefix (isAncestor_lt v.edge) (fun _ h => h) g.labels (preservedEdge g.parents),
      g.incoming (Item1IntrinsicDescriptorMachine.lower t p x) v.edge⟩
  let saved : In target.value.caps := by
    intro a x
    have link := target.valid.edge x
    exact ⟨target.value.child x,(target.valid.child x).prefix
      (Nat.lt_trans (isAncestor_lt link) (isAncestor_lt target.edge)) (fun _ h => h) g.labels (preservedEdge g.parents),
      g.captured link⟩
  let env : In (args t p ++ target.value.caps) := @appendEnv _ (Ref (V := V) src q.table g.world g.world.active) _ _ actual saved
  exact ⟨⟨g.world,q.table,.retain q.history,_,target.value.body p,env,target.value.grade,
    target.value.funded p,q.nextAddress⟩,g.down,Nat.le_of_eq g.active.symm,fun _ h => h⟩

private theorem fixedFamily {tab : Directory I} (order : Ordered src tab) {i f} (reg : Declares tab i f)
    {a : ValidArray} (c : ExpansionContext a) (pivot : c.parentColumn = i) :
    renameFamily (copyNames src c) f = f := by
  obtain ⟨recipe,h,rfl⟩ := reg
  apply congrArg (Sigma.mk _)
  funext n
  exact (order h).payloadFixed recipe.body c pivot n

private def forwardEnv {tab : Directory I} {w : World} {a : Item1IntrinsicQuantified.Tag I}
    (k : Ref (V := V) src tab w w.active (.base (kont a))) (x : Ref (V := V) src tab w w.active (.base a)) :
    Item1IntrinsicStoredValue.Env (V := V) src tab w w.active [.base (kont a),.base a] := by
  rintro t ⟨(_|(_|i)),hit⟩
  · cases hit; exact k
  · cases hit; exact x
  · exact nomatch hit

/-- Expose the pivot of the inherited key, read the two fields of the actual
token and set the program counter to an ordinary call in the copied matrix. -/
noncomputable def openToken (routing : Item1IntrinsicExpose.Routing) (q : State src V)
    {Y r D n} (wide : r+2 ≤ V) (m : Var q.context (.marker Y r D)) (t : Var q.context (Token n Y))
    (k : Var q.context (.base (kont ⟨r,D n⟩))) : Step q := by
  let key := q.env m
  let token := q.env t
  let caller := q.env k
  let fields := Item1IntrinsicStoredLookup.read token key.valid.shape.2 key.valid.shape.1
  have registered : isAncestor q.world.matrix.val.raw (r+2) key.col token.col = true :=
    by change isAncestor _ _ key.value.col token.col = true; rw [←fields.keyAt]; exact fields.key.edge
  let before := isAncestor_lt token.edge
  let move := Item1IntrinsicUnpackGeometry.fromEdge routing q.world key.edge registered before 0
  let c := move.expansion
  have inside {i : Nat} (h : i < q.world.active) : i < c.lastIndex := Nat.lt_of_lt_of_eq h move.atUse.symm
  let σ := copyNames src c
  let newTab := Directory.copy src q.table c
  let val := fields.payload
  let pos := isAncestor_lt val.edge
  have lab (i : Nat) (hi : i<c.lastIndex) :
      move.world.labels (Item1RankedReference.copyColumn c 1 i) = q.world.labels i := by
    rw [←move.relocation]; exact move.mapLabel i (move.atUse ▸ hi)
  have edges {l i j} (hj : j<c.lastIndex) (e : isAncestor q.world.matrix.val.raw l i j = true) :
      isAncestor move.world.matrix.val.raw l (Item1RankedReference.copyColumn c 1 i) (Item1RankedReference.copyColumn c 1 j) = true := by
    rw [←move.relocation]; exact move.mapEdge (move.atUse ▸ hj) e
  let copy := val.value.rename σ (Item1RankedReference.copyColumn c 1)
  have present := Valid.copy c q.history.ordered val.valid (inside (Nat.lt_trans pos before)) lab edges
  have reaches : isAncestor move.world.matrix.val.raw (row (σ.tag (.base ⟨r,D n⟩))) copy.col move.world.active = true := by
    rw [σ.rowTag,Value.rename_col,←move.relocation,←move.atToken]
    exact move.mapEdge before val.edge
  let copied : Ref (V := V) src newTab move.world move.world.active (σ.tag (.base ⟨r,D n⟩)) := ⟨copy,present,reaches⟩
  have same := fixedFamily (f := ⟨r,D⟩) q.history.ordered key.valid.shape.2 c move.atMarker
  have stable : σ.tag (.base ⟨r,D n⟩) = .base ⟨r,D n⟩ := congrArg (fun f : Family I => Tag.base ⟨f.1,f.2 n⟩) same
  let returned : Ref (V := V) src newTab move.world move.world.active (.base ⟨r,D n⟩) := stable ▸ copied
  let retained : Ref (V := V) src newTab move.world move.world.active (.base (kont ⟨r,D n⟩)) :=
    ⟨caller.value,caller.valid.prefix (isAncestor_lt caller.edge)
      (fun lo d => d.retained src c (inside lo)) move.labels (preservedEdge move.parents),
      move.incoming (by change r+1 < r+2; omega) caller.edge⟩
  exact ⟨⟨move.world,newTab,q.history.copy c,_,Item1IntrinsicUnpack.forward wide,forwardEnv retained returned,
    0,Nat.le_refl _,q.nextAddress⟩,move.down,move.beyond,
    fun lo hit => (Directory.copyOld c (inside lo)).trans hit⟩

end Item1IntrinsicStoredTransfers
