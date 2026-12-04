import Z2BM4.Source.IntrinsicGeometry

namespace Item1IntrinsicExpose

open YesMetaZFC.BMS StabilityFrame Item1IntrinsicGeometry

open Item1OpenHandleSelection (CallableAt)

/-- The returned placement restores captures at their own rows while admitting
incoming arguments of lower row. The original heap prefix stays in place. -/
structure CallEntry (w : World) (r b : Nat) where
  world : World
  down : GeneratedStrictDescent world.matrix w.matrix
  active : world.active = w.active
  labels : ∀ i < w.active, world.labels i = w.labels i
  parents : ∀ i < w.active, ∀ k, parent k world.matrix.val.raw i = parent k w.matrix.val.raw i
  incoming : ∀ {k i}, k < r → isAncestor w.matrix.val.raw k i w.active = true →
    isAncestor world.matrix.val.raw k i world.active = true
  captured : ∀ {k i}, isAncestor w.matrix.val.raw k i b = true →
    isAncestor world.matrix.val.raw k i world.active = true

/-- A finite exposure schedule. Its final expansion uses the selected
record and exactly its requested saved grade. -/
inductive Route (r b grade : Nat) : World → World → Prop where
  | invoke {w addr} (p : Pivot w r addr) (target : p.binder = b) :
      Route r b grade w (enter p grade).successor
  | prepare {w H addr final} (p : Pivot w H addr) (above : r ≤ H)
      (pending : ¬ (H = r ∧ p.binder = b))
      (tail : Route r b grade (enter p 0).successor final) : Route r b grade w final

theorem Route.index {w v : World} {r b grade} (schedule : Route r b grade w v) :
    LastCopy w.matrix.val v.matrix.val (grade+2) := by
  induction schedule with
  | invoke p _ => exact (enter p _).index
  | prepare p _ _ _ tail => exact tail.prepend ((enter p 0).index.prepare (by decide))

private theorem highest (w : World) {r b} (edge : isAncestor w.matrix.val.raw r b w.active = true) :
    ∃ H a, r ≤ H ∧ CallableAt w.matrix H w.active a := by
  let h := HeightDescent.height_l w.matrix.val
  let a := w.matrix.val.raw
  let present (k : Nat) := (parent k a w.active).isSome
  have bounded {k i} (has : parent k a w.active = some i) : k < h :=
    row_lt_uniformHeight_of_entry?_eq_some (HeightDescent.uniform_l _)
      (parent_some_entry_lt has).choose_spec.choose_spec.2.1
  cases par : parent r a w.active with
  | none => exact Bool.noConfusion ((isAncestor_eq_false_of_parent_none par).symm.trans edge)
  | some j =>
    have has : present r = true := by simp [present,par]
    cases top : greatestBelow? h present with
    | none => exact Bool.noConfusion (((greatestBelow?_eq_none_iff.mp top) r (bounded par)).symm.trans has)
    | some H =>
      obtain ⟨_,occupied,biggest⟩ := greatestBelow?_eq_some_iff.mp top
      cases bind : parent H a w.active with
      | none => simp [present,bind] at occupied
      | some m =>
        refine ⟨H,m,biggest r (bounded par) has,w.inside,bind,?_⟩
        intro k larger
        cases other : parent k a w.active with
        | none => rfl
        | some i => exact (Nat.not_le_of_lt larger (biggest k (bounded other) (by simp [present,other]))).elim

private theorem existsEntry (wf : WellFounded GeneratedStrictDescent) (start : World) (r b grade : Nat) :
    isAncestor start.matrix.val.raw r b start.active = true →
      ∃ e : CallEntry start r b, Route r b grade start e.world := by
  induction start using (InvImage.wf World.matrix wf).induction with
  | h w ih =>
    intro edge
    obtain ⟨H,a,high,site⟩ := highest w edge
    let p : Pivot w H (w.labels a) := ⟨a,site,rfl⟩
    by_cases hit : H = r ∧ a = b
    · obtain ⟨rfl,rfl⟩ := hit
      let move := enter p grade
      exact ⟨⟨move.successor,move.down,move.successorActive,fun _ old => move.successorLabel old,
        fun _ old => move.successorParent old,fun low operand => (move.operandAtEntry low operand rfl).1,
        fun saved => (move.savedBinder saved rfl).1⟩,.invoke p rfl⟩
    · let peel := enter p 0
      have still : isAncestor peel.successor.matrix.val.raw r b peel.successor.active = true := by
        rcases Nat.eq_or_lt_of_le high with same | lower
        · subst H
          have before : b < a := by
            have := ancestor_le_parent site.binding edge
            have ne : b ≠ a := fun eq => hit ⟨rfl,eq.symm⟩
            omega
          have saved := (isAncestor_iff_of_intermediate before (direct_parent_isAncestor site.binding)).mp edge
          exact (peel.savedBinder saved rfl).1
        · exact (peel.operandAtEntry lower edge rfl).1
      obtain ⟨next,schedule⟩ := ih peel.successor peel.down still
      refine ⟨⟨next.world,next.down.trans peel.down,next.active.trans peel.successorActive,
        fun i old => (next.labels i (peel.successorActive ▸ old)).trans (peel.successorLabel old),
        fun i old k => (next.parents i (peel.successorActive ▸ old) k).trans (peel.successorParent old k),
        fun lower arg => next.incoming lower (peel.operandAtEntry (Nat.lt_of_lt_of_le lower high) arg rfl).1,
        fun saved => next.captured (peel.successorEdge (isAncestor_lt edge) saved)⟩,
        .prepare p high hit schedule⟩

/-- The local hypothesis consumed by the evaluator. Clients can supply finite
pivot searches independently of a well-ordering proof for the matrix system. -/
structure Routing : Prop where
  find (w : World) (r b grade : Nat) (edge : isAncestor w.matrix.val.raw r b w.active = true) :
    ∃ e : CallEntry w r b, Route r b grade w e.world

instance : Coe (WellFounded GeneratedStrictDescent) Routing where
  coe wf := ⟨existsEntry wf⟩

noncomputable def callFromEdge (routing : Routing) (w : World) {r b : Nat}
    (edge : isAncestor w.matrix.val.raw r b w.active = true) (grade : Nat) : CallEntry w r b :=
  Classical.choose (routing.find w r b grade edge)

theorem callRoute (routing : Routing) (w : World) {r b : Nat}
    (edge : isAncestor w.matrix.val.raw r b w.active = true) (grade : Nat) :
    Route r b grade w (callFromEdge routing w edge grade).world :=
  Classical.choose_spec (routing.find w r b grade edge)

end Item1IntrinsicExpose
