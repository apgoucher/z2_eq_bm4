import Z2BM4.Source.IntrinsicExpose

namespace Item1IntrinsicCallReserve

open YesMetaZFC.BMS StabilityFrame

open Item1IntrinsicGeometry

open Item1IntrinsicExpose (Route)

/-- The selected entry follows a sequence of earlier, vacant columns. The
same incoming and captured references are readable at each of the columns. -/
structure Reserves (w : World) (r b grade count : Nat) where
  world : World
  down : GeneratedStrictDescent world.matrix w.matrix
  index : LastCopy w.matrix.val world.matrix.val (grade+count+2)
  width : world.matrix.val.raw.length ≤ (grade+count+2+1)*w.active
  mark : Fin (count+1) → Nat
  last : mark (Fin.last count) = world.active
  beyond : ∀ i, w.active ≤ mark i
  chain : ∀ i j, i < j → ∀ k < r, isAncestor world.matrix.val.raw k (mark i) (mark j) = true
  room : world.active + (grade+2) ≤ world.matrix.val.raw.length
  labels : ∀ i < w.active, world.labels i = w.labels i
  parents : ∀ i < w.active, ∀ k, parent k world.matrix.val.raw i = parent k w.matrix.val.raw i
  incoming : ∀ j {k i}, k < r → isAncestor w.matrix.val.raw k i w.active = true →
    isAncestor world.matrix.val.raw k i (mark j) = true
  captured : ∀ j {k i}, isAncestor w.matrix.val.raw k i b = true →
    isAncestor world.matrix.val.raw k i (mark j) = true

private def atPivot {w r a} (p : Pivot w r a) (grade count : Nat) : Reserves w r p.binder grade count := by
  let c := enter p (grade+count)
  have fit (i : Fin (count+1)) : i.val+1 ≤ grade+count+2 := by have := i.isLt; omega
  let mark (i : Fin (count+1)) := c.copy.copyPosition (i.val+1) 0
  refine ⟨padded p grade count,(paddedBounds p grade count).1,c.index,c.copyWidth,mark,rfl,?_,?_,(paddedBounds p grade count).2.2,
    fun i old => c.laterLabel (fit (Fin.last count)) old,fun i old k => c.laterParent (fit (Fin.last count)) old k,?_,?_⟩
  · intro i
    change w.active ≤ (c.worldAt i (fit i)).active
    rw [c.laterActive]
    exact Nat.le_add_right _ _
  · intro i j before k low
    have below : k < c.copy.maximalRow := by rw [c.atRow]; exact low
    exact c.copy.first_copy_ancestor_of_lt (fit j) (Nat.succ_lt_succ before) below
  · intro j k i low edge
    exact (c.laterOperand (fit j) low edge rfl).1
  · intro j k i edge
    exact (c.laterSavedBinder (fit j) edge rfl).1

private theorem fromRoute {w ordinary : World} {r b grade} (route : Route r b grade w ordinary)
    (count : Nat) (before : b < w.active) : Nonempty (Reserves w r b grade count) := by
  induction route with
  | invoke p eq => exact ⟨eq ▸ atPivot p grade count⟩
  | @prepare w H addr v pivot high _ _ ih =>
    let peel := enter pivot 0
    obtain ⟨tail⟩ := ih (peel.successorActive ▸ before)
    refine ⟨⟨tail.world,tail.down.trans peel.down,tail.index.prepend (peel.index.prepare (by decide)),
      peel.successorActive ▸ tail.width,tail.mark,tail.last,?_,tail.chain,tail.room,?_,?_,?_,?_⟩⟩
    · intro i; exact Nat.le_trans (Nat.le_of_eq peel.successorActive.symm) (tail.beyond i)
    · intro i old
      exact (tail.labels i (peel.successorActive ▸ old)).trans (peel.successorLabel old)
    · intro i old k
      exact (tail.parents i (peel.successorActive ▸ old) k).trans (peel.successorParent old k)
    · intro j k i low edge
      exact tail.incoming j low (peel.operandAtEntry (Nat.lt_of_lt_of_le low high) edge rfl).1
    · intro j k i edge
      exact tail.captured j (peel.successorEdge before edge)

noncomputable def fromEdge (routing : Item1IntrinsicExpose.Routing) (w : World) {r b : Nat}
    (edge : isAncestor w.matrix.val.raw r b w.active = true) (grade count : Nat) : Reserves w r b grade count :=
  Classical.choice (fromRoute (Item1IntrinsicExpose.callRoute routing w edge grade) count (isAncestor_lt edge))

end Item1IntrinsicCallReserve
