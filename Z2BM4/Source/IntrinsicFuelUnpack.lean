import Z2BM4.Source.IntrinsicStoredFuel

namespace Item1IntrinsicFuelUnpack

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var)

open Item1IntrinsicDescriptorHeap (NameSource Token)

open Item1IntrinsicDeclarationHistory (Directory)

open Item1IntrinsicGeometry (World)

open Item1IntrinsicStoredValue (Ref)

open Item1IntrinsicStoredFuel (Funded EnvFunded)

open Item1IntrinsicFuelAllocation (Chain)

open Item1IntrinsicStoredTransfers (State openToken)

open Item1IntrinsicQuantified (kont)

open Item1RankedReference (copyColumn)

variable {I : Structure sig} {V H : Nat} {src : NameSource I}

private theorem retype {tab : Directory I} {w : World} {i a b} (h : a=b)
    (v : Ref (V := V) src tab w i a) (paid : Funded w H v.value) :
    Funded w H ((h ▸ v : Ref (V := V) src tab w i b).value) := by
  cases h; exact paid

/-- Both references supplied to the forwarding call retain the chains of
their actual records. The payload and every capture move together. -/
theorem openToken_funded (routing : Item1IntrinsicExpose.Routing) (q : State src V)
    {Y r D n} (wide : r+2 ≤ V) (m : Var q.context (.marker Y r D)) (t : Var q.context (Token n Y))
    (k : Var q.context (.base (kont ⟨r,D n⟩))) (paid : EnvFunded H q.env) :
    let out := (openToken routing q wide m t k).out
    EnvFunded H out.env ∧ Nonempty (Chain out.world H out.world.active out.fuel) := by
  let token := q.env t
  let caller := q.env k
  let key := q.env m
  let fields := Item1IntrinsicStoredLookup.read token key.valid.shape.2 key.valid.shape.1
  have registered : isAncestor q.world.matrix.val.raw (r+2) key.col token.col = true := by
    change isAncestor _ _ key.value.col token.col = true
    rw [←fields.keyAt]; exact fields.key.edge
  let before := isAncestor_lt token.edge
  let move := Item1IntrinsicUnpackGeometry.fromEdge routing q.world key.edge registered before 0
  let c := move.expansion
  let val := fields.payload
  have fieldPaid : Funded q.world H val.value := (paid t).child _
  have retained : Funded move.world H caller.value := (paid k).prefix caller.valid (isAncestor_lt caller.edge)
    (Item1IntrinsicRepresentatives.preservedEdge move.parents)
  have copyPaid : Funded move.world H (val.value.rename (Item1IntrinsicCopyNames.copyNames src c) (copyColumn c 1)) := by
    apply fieldPaid.copy val.valid c (Nat.lt_of_lt_of_eq (Nat.lt_trans (isAncestor_lt val.edge) before) move.atUse.symm)
    intro k i j hj edge
    change isAncestor _ _ (copyColumn move.expansion 1 i) (copyColumn move.expansion 1 j) = true
    rw [←move.relocation]
    exact move.mapEdge (move.atUse ▸ hj) edge
  refine ⟨?_,⟨⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩⟩
  rintro a ⟨(_|(_|i)),hit⟩
  · cases hit; exact retained
  · cases hit; apply retype; exact copyPaid
  · contradiction

end Item1IntrinsicFuelUnpack
