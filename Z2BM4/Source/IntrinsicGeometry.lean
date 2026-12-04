import Z2BM4.Source.OpenHandleSelection
import Z2BM4.Source.OpenWitnessEdges

namespace Item1IntrinsicGeometry

open YesMetaZFC.BMS StabilityFrame Item1Reduction.Copy

open Item1OpenHandleSelection (CallableAt)

open Item1OpenRowInvocation (reload)

open Item1OpenWitnessEdges (Attached MarkerMove)

open Item1CopiedOpening (copyColumns)

structure World where
  matrix : GeneratedArray
  labels : Nat → Nat
  active : Nat
  inside : active < matrix.val.raw.length

/-- The selected address must be the direct parent at the highest live
row of this exact active column. -/
structure Pivot (w : World) (row addr : Nat) where
  binder : Nat
  site : CallableAt w.matrix row w.active binder
  named : w.labels binder = addr

private def World.discard (w : World) : Nat := w.matrix.val.raw.length-(w.active+1)

/-- Exposing the active column cuts exactly its suffix of the inherited matrix. -/
def World.prepared (w : World) : GeneratedArray :=
  ⟨zeroIterate w.discard w.matrix.val,by
    have le := zeroIterate_descentOrEqual (array := w.matrix.val) (Nat.sub_le _ (w.active+1))
    exact le.elim (fun same => (congrArg Generated same).mpr w.matrix.property) (strictDescent_generated w.matrix.property)⟩

private theorem World.remaining (w : World) : w.matrix.val.raw.length - w.discard = w.active + 1 := by
  have := w.inside; unfold discard; omega

theorem World.preparedLength (w : World) : w.prepared.val.raw.length = w.active+1 :=
  (length_zeroIterate _ _).trans w.remaining

private theorem untrim (v : BMSArray) (r i : Nat) : parent r (trimZeroRows v) i = parent r v i := by
  by_cases live : r < trimHeight v
  · exact parent_trimZeroRows_of_lt _ live _
  · rw [parent_trimZeroRows_eq_none_of_le _ (Nat.le_of_not_gt live)]
    cases eq : parent r v i with
    | none => rfl
    | some j =>
      obtain ⟨_,_,_,hit,lt⟩ := parent_some_entry_lt eq
      exact (live (row_lt_trimHeight_of_entry?_eq_some_of_ne_zero hit (by omega))).elim

theorem World.preparedParents (w : World) {col} (within : col ≤ w.active) (r : Nat) :
    parent r w.prepared.val.raw col = parent r w.matrix.val.raw col := by
  change parent r (zeroIterate w.discard w.matrix.val).raw col = _
  rw [raw_zeroIterate,w.remaining,untrim]
  apply parent_eq_of_entry?_eq_below
  · simp; have := w.inside; omega
  · exact Nat.lt_of_le_of_lt within w.inside
  · intro j old k
    simp only [entry?,List.getElem?_take_of_lt (show j < w.active+1 by omega)]

private theorem World.preparedCapture (w : World) {x rows addr} (before : x ≤ w.active)
    (path : Attached w.matrix.val w.labels x rows addr) : Attached w.prepared.val w.labels x rows addr := by
  by_cases zero : w.discard = 0
  · change Attached (zeroIterate w.discard w.matrix.val) w.labels x rows addr
    simpa only [zero,zeroIterate_zero] using path
  · have move : MarkerMove w.matrix w.labels x w.prepared w.labels x :=
      .resize w.labels (Nat.pos_of_ne_zero zero) (by rw [w.remaining]; omega) rfl
    exact move.protect.2 rows addr path

/-- A call site contains exactly the pivot of the exposed prefix. The
ordinal descent and all successor slot proofs are derived from these fields. -/
structure CallSite {w : World} {row addr : Nat} (pivot : Pivot w row addr) (grade : Nat) where
  copy : ExpansionContext w.prepared.val
  atUse : copy.lastIndex = w.active
  atRow : copy.maximalRow = row
  atTarget : copy.parentColumn = pivot.binder

/-- The call uses the selected physical binder and the given saved grade.
The prefix and copy parameters are computed directly from the incoming world. -/
def enter {w : World} {row addr : Nat} (p : Pivot w row addr) (grade : Nat) : CallSite p grade := by
  let b := w.prepared
  have len : b.val.raw.length = w.active+1 := w.preparedLength
  have edge : parent row b.val.raw w.active = some p.binder := (w.preparedParents (Nat.le_refl _) row).trans p.site.binding
  have fits : w.active < b.val.raw.length := by rw [len]; omega
  let col := b.val.raw[w.active]'fits
  have last : b.val.raw[w.active]? = some col := List.getElem?_eq_some_iff.mpr ⟨fits,rfl⟩
  have highest : maximalParentRow b.val.raw = some row := by
    obtain ⟨_,_,_,upper,_⟩ := parent_some_entry_lt edge
    change (b.val.raw[w.active]?.bind (·[row]?)) = some _ at upper
    simp only [last,Option.bind_some] at upper
    simp only [maximalParentRow,len,last,Option.map_some,Option.getD_some,greatestBelow?_eq_some_iff]
    refine ⟨(List.getElem?_eq_some_iff.mp upper).1,by simp [edge] ,?_⟩
    intro r _ hasParent
    by_cases below : r ≤ row
    · exact below
    · change (parent r w.prepared.val.raw w.active).isSome = true at hasParent
      rw [w.preparedParents (Nat.le_refl _) r,p.site.highest _ (Nat.lt_of_not_ge below)] at hasParent
      contradiction
  exact ⟨⟨w.active,row,p.binder,len,highest,edge⟩,rfl,rfl,rfl⟩

variable {w : World} {row addr d : Nat} {p : Pivot w row addr}

/-- Any positive copy starts with the callee as the new active marker.
Copy zero is available to carry all the caller's original operand addresses. -/
def CallSite.worldAt (s : CallSite p d) (j : Nat) (fit : j+1 ≤ d+2) : World :=
  ⟨reload w.prepared d,copyColumns s.copy w.labels,s.copy.copyPosition (j+1) 0,
    s.copy.copyPosition_lt_length fit s.copy.blockLength_pos⟩

def CallSite.successor (s : CallSite p d) : World := s.worldAt 0 (by omega)

theorem CallSite.down (s : CallSite p d) : GeneratedStrictDescent s.successor.matrix w.matrix := by
  have step : GeneratedStrictDescent s.successor.matrix w.prepared := .single (Item1OpenRowInvocation.invoke s.copy d).1
  have le := zeroIterate_descentOrEqual (array := w.matrix.val) (Nat.sub_le _ (w.active+1))
  rcases le with same | lower
  · exact (show w.prepared = w.matrix from Subtype.ext same) ▸ step
  · exact step.trans (RepresentationDescentSystem.generatedStrictDescent_of_strictDescent w.matrix.property lower)

/-- The preparations for a transfer only truncate and make binary copies. -/
inductive Preparation : ValidArray → ValidArray → Prop where
  | refl (a) : Preparation a a
  | step {a b : ValidArray} {i : Nat} (live : a.raw ≠ []) (small : i ≤ 2)
      (rest : Preparation (a.expand i) b) : Preparation a b

theorem Preparation.trans {a b c : ValidArray} (ab : Preparation a b) (bc : Preparation b c) :
    Preparation a c := by
  induction ab with
  | refl => exact bc
  | step live small _ tail => exact .step live small (tail bc)

private theorem Preparation.truncate (a : ValidArray) (k : Nat) (fits : k ≤ a.raw.length) :
    Preparation a (zeroIterate k a) := by
  induction k generalizing a with
  | zero => exact .refl a
  | succ k ih =>
    have live : a.raw ≠ [] := by intro empty; simp [empty] at fits
    have width : (a.expand 0).raw.length = a.raw.length - 1 := length_zeroIterate 1 a
    exact .step live (i := 0) (Nat.zero_le _) (ih (a.expand 0) (by omega))

/-- The index of the last expansion is specified at the actual endpoint. -/
def LastCopy (a b : ValidArray) (i : Nat) : Prop :=
  ∃ u, Preparation a u ∧ u.raw ≠ [] ∧ b = u.expand i

theorem LastCopy.prepend {a b c : ValidArray} {i} (ab : Preparation a b)
    (last : LastCopy b c i) : LastCopy a c i := by
  obtain ⟨u,prep,live,eq⟩ := last
  exact ⟨u,ab.trans prep,live,eq⟩

theorem LastCopy.prepare {a b : ValidArray} {i} (last : LastCopy a b i) (small : i ≤ 2) :
    Preparation a b := by
  obtain ⟨u,prep,live,rfl⟩ := last
  exact prep.trans (.step live small (.refl _))

theorem CallSite.index (s : CallSite p d) : LastCopy w.matrix.val s.successor.matrix.val (d+2) := by
  have live : w.prepared.val.raw ≠ [] := by
    intro empty
    have len := w.preparedLength
    rw [empty] at len
    simp at len
  exact ⟨w.prepared.val, Preparation.truncate _ _ (Nat.sub_le _ _),live,rfl⟩

/-- Truncation before a call removes every column to the right of the active
column. The bad block copied by the terminal expansion fits in that prefix. -/
theorem CallSite.copyWidth (s : CallSite p d) :
    s.successor.matrix.val.raw.length ≤ (d+2+1) * w.active := by
  change (w.prepared.val.expand (d+2)).raw.length ≤ _
  rw [s.copy.length_expand]
  have inside := s.copy.parentColumn_lt_lastIndex
  have splitCol : s.copy.parentColumn + s.copy.blockLength = w.active := by
    unfold ExpansionContext.blockLength; rw [← s.atUse]; omega
  rw [← splitCol,Nat.mul_add]
  exact Nat.add_le_add_right (by
    have bigger := Nat.mul_le_mul_right s.copy.parentColumn (show 1 ≤ d+2+1 by omega)
    simpa using bigger) _

private theorem copiedLabel {a : ValidArray} (c : ExpansionContext a) (cols : Nat → Nat)
    (s : Slot c) (j : Nat) : copyColumns c cols (place c j s) = cols (place c 0 s) := by
  obtain ⟨_,_,path,read,same⟩ := Item1CopiedOpening.readCopiedColumn c (Nat.le_refl j) s [] rfl cols
  cases Option.some.inj path
  cases Option.some.inj read
  exact same

private theorem placedBefore {a : ValidArray} (c : ExpansionContext a) (b : Nat) (lt : b < c.lastIndex) :
    ∃ slot : Slot c, place c 0 slot = b ∧ ∀ j, place c j slot = Item1RankedReference.copyColumn c j b := by
  by_cases outer : b < c.parentColumn
  · exact ⟨.inl ⟨b,outer⟩,rfl,fun _ => by simp [place,Item1RankedReference.copyColumn,outer]⟩
  · let u : Fin c.blockLength := ⟨b-c.parentColumn,by unfold ExpansionContext.blockLength; omega⟩
    exact ⟨.inr u,by simp [place,u,Nat.add_sub_of_le (Nat.le_of_not_gt outer)] ,
      fun _ => by simp [place,Item1RankedReference.copyColumn,outer,u]⟩

private theorem prefixEdge {a : ValidArray} (c : ExpansionContext a) {r b n j} (inside : j ≤ n)
    (older : b < c.parentColumn) (link : isAncestor a.raw r b c.parentColumn = true) :
    isAncestor (a.expand n).raw r b (c.copyPosition j 0) = true := by
  let binder : Slot c := .inl ⟨b,older⟩
  let tip : Fin c.blockLength := ⟨0,c.blockLength_pos⟩
  have old : isAncestor a.raw r (place c 0 binder) (c.copyPosition 0 tip) = true := by
    simpa only [place,binder,tip,ExpansionContext.copyPosition_zero,Nat.add_zero] using link
  obtain ⟨t,_,stored,_,_⟩ := ancestor_entries_lt old
  have hit := Item1RankedReference.ancestor_after_copy c r n j t inside binder tip old stored
  exact (by simpa only [isAncestor, List.contains_iff_mem,place,binder,tip] using List.mem_of_find?_eq_some hit)

/-- Choose the operand binder before the callee asks for any of its
captures. Its own paths and the edge from the new active column to this
particular binder are transported in a single expansion. -/
theorem CallSite.operand (s : CallSite p d) {j r b value : Nat} (fit : j+1 ≤ d+2) (lower : r < row)
    (edge : isAncestor w.matrix.val.raw r b w.active = true) (tag : w.labels b = value) :
    let v := s.worldAt j fit
    let target := Item1RankedReference.copyColumn s.copy j b
    isAncestor v.matrix.val.raw r target v.active = true ∧ v.labels target = value ∧
      ∀ path x, Attached w.matrix.val w.labels b path x → Attached v.matrix.val v.labels target path x := by
  intro v target
  let c := s.copy
  have old : isAncestor w.prepared.val.raw r b c.lastIndex = true := by
    rw [s.atUse]
    exact (isAncestor_congr_below (fun z le => w.preparedParents le r)).trans edge
  have lt := isAncestor_lt old
  obtain ⟨slot,atOld,after⟩ := placedBefore c b lt
  have moved := MarkerMove.copy c w.labels slot (d := d) (show j ≤ d+2 by omega)
  have tag' := copiedLabel c w.labels slot j
  refine ⟨?_,(congrArg v.labels (after j).symm).trans (tag'.trans ((congrArg w.labels atOld).trans tag)),?_⟩
  · change isAncestor (w.prepared.val.expand (d+2)).raw r (Item1RankedReference.copyColumn c j b) (c.copyPosition (j+1) 0) = true
    have low : r < c.maximalRow := s.atRow ▸ lower
    by_cases outer : b < c.parentColumn
    · rw [Item1RankedReference.copyColumn,if_pos outer]
      have pivotEdge := isAncestor_of_lt_row low (direct_parent_isAncestor c.parent_eq)
      exact prefixEdge c fit outer ((isAncestor_iff_of_intermediate outer pivotEdge).mp old)
    · have left := Nat.le_of_not_gt outer
      let u : Fin c.blockLength := ⟨b-c.parentColumn,by unfold ExpansionContext.blockLength; omega⟩
      have original : c.parentColumn + u = b := Nat.add_sub_of_le left
      rw [Item1RankedReference.copyColumn,if_neg outer]
      exact (ancestry_between_copies c (Nat.lt_succ_self j) fit u.isLt c.blockLength_pos).mpr
        ⟨low,original ▸ old,.inl rfl⟩
  · intro path x atBinder
    change Attached _ _ (Item1RankedReference.copyColumn c j b) path x
    rw [← after]
    apply moved.protect.2 path x
    rw [atOld]
    exact w.preparedCapture (Nat.le_of_lt (isAncestor_lt edge)) atBinder

/-- At the first positive copy the received binder has exactly its old
column number. Its label and every capture path are read there. -/
theorem CallSite.operandAtEntry (s : CallSite p d) {r b value : Nat} (lower : r < row)
    (edge : isAncestor w.matrix.val.raw r b w.active = true) (tag : w.labels b = value) :
    isAncestor s.successor.matrix.val.raw r b s.successor.active = true ∧ s.successor.labels b = value ∧
      ∀ path x, Attached w.matrix.val w.labels b path x → Attached s.successor.matrix.val s.successor.labels b path x := by
  have stays : Item1RankedReference.copyColumn s.copy 0 b = b := by
    unfold Item1RankedReference.copyColumn
    split <;> rename_i h
    · rfl
    · rw [ExpansionContext.copyPosition_zero,Nat.add_sub_of_le (Nat.le_of_not_gt h)]
  have delivered := s.operand (j := 0) (by omega) lower edge tag
  dsimp only at delivered
  rw [stays] at delivered
  exact delivered

/-- At the default entry copy, every older marker is still physically
present at its original column, with all paths rooted there preserved. -/
theorem CallSite.original (s : CallSite p d) {b : Nat} (older : b < w.active) :
    s.successor.labels b = w.labels b ∧ ∀ path x, Attached w.matrix.val w.labels b path x →
      Attached s.successor.matrix.val s.successor.labels b path x := by
  obtain ⟨slot,atB,_⟩ := placedBefore s.copy b (s.atUse ▸ older)
  have move := MarkerMove.copy s.copy w.labels slot (j := 0) (d := d) (Nat.zero_le _)
  have tag := copiedLabel s.copy w.labels slot 0
  rw [atB] at tag
  refine ⟨tag,?_⟩
  intro path x source
  have kept := w.preparedCapture (Nat.le_of_lt older) source
  rw [← atB] at kept
  have copied := move.protect.2 path x kept
  rw [atB] at copied
  exact copied

/-- The first positive copy starts at the old active column number. Its
incoming edges and label can change there. Every earlier column is retained. -/
theorem CallSite.successorActive (s : CallSite p d) : s.successor.active = w.active := by
  change s.copy.copyPosition 1 0 = w.active
  rw [ExpansionContext.copyPosition,ExpansionContext.copyStart,Nat.one_mul,Nat.add_zero,
    ExpansionContext.blockLength,Nat.add_sub_of_le (Nat.le_of_lt s.copy.parentColumn_lt_lastIndex),s.atUse]

theorem CallSite.successorLabel (s : CallSite p d) {b} (older : b < w.active) :
    s.successor.labels b = w.labels b := (s.original older).1

/-- The direct parent at every row of a retained heap column is identical
in the matrices on the two sides of the call, including a missing parent. -/
theorem CallSite.successorParent (s : CallSite p d) {col} (older : col < w.active) (r : Nat) :
    parent r s.successor.matrix.val.raw col = parent r w.matrix.val.raw col := by
  change parent r (trimZeroRows (expandRaw w.prepared.val.raw (d+2))) col = _
  rw [untrim,s.copy.parent_expandRaw_eq_of_lt_lastIndex (d+2) r (s.atUse ▸ older)]
  exact w.preparedParents (Nat.le_of_lt older) r

theorem CallSite.successorEdge (s : CallSite p d) {b col r} (older : col < w.active)
    (old : isAncestor w.matrix.val.raw r b col = true) : isAncestor s.successor.matrix.val.raw r b col = true :=
  (isAncestor_congr_below (fun _ le => s.successorParent (Nat.lt_of_le_of_lt le older) r)).trans old

/-- A binder captured by the selected closure remains the very same
column as well. It becomes an ancestor at its own row, even above the
pivot, and keeps its nested captures for a subsequent call. -/
theorem CallSite.savedBinder (s : CallSite p d) {r b x : Nat}
    (old : isAncestor w.matrix.val.raw r b p.binder = true) (tag : w.labels b = x) :
    isAncestor s.successor.matrix.val.raw r b s.successor.active = true ∧ s.successor.labels b = x ∧
      ∀ path y, Attached w.matrix.val w.labels b path y → Attached s.successor.matrix.val s.successor.labels b path y := by
  have before := isAncestor_lt old
  have beforeUse := parent_some_lt p.site.binding
  have prefixHit : isAncestor w.prepared.val.raw r b s.copy.parentColumn = true := by
    rw [s.atTarget]
    exact (isAncestor_congr_below (fun z le => w.preparedParents (Nat.le_trans le (Nat.le_of_lt beforeUse)) r)).trans old
  have keep := s.original (Nat.lt_trans before beforeUse)
  exact ⟨prefixEdge s.copy (by omega) (s.atTarget ▸ before) prefixHit,keep.1.trans tag,keep.2⟩

/-- Extra copies before the chosen entry advance the active column.
All copies in this call belong to a single, strictly smaller matrix. -/
theorem CallSite.laterActive (s : CallSite p d) {j} (fit : j+1 ≤ d+2) :
    (s.worldAt j fit).active = w.active + j * s.copy.blockLength := by
  have first := s.successorActive
  change s.copy.copyPosition 1 0 = w.active at first
  change s.copy.copyPosition (j+1) 0 = _
  simp only [ExpansionContext.copyPosition,ExpansionContext.copyStart,Nat.add_zero,
    Nat.succ_mul] at first ⊢
  omega

theorem CallSite.laterDown (s : CallSite p d) {j} (fit : j+1 ≤ d+2) :
    GeneratedStrictDescent (s.worldAt j fit).matrix w.matrix := s.down

theorem CallSite.laterLabel (s : CallSite p d) {j b} (fit : j+1 ≤ d+2) (older : b < w.active) :
    (s.worldAt j fit).labels b = w.labels b := s.successorLabel older

theorem CallSite.laterParent (s : CallSite p d) {j col} (fit : j+1 ≤ d+2) (older : col < w.active) (r : Nat) :
    parent r (s.worldAt j fit).matrix.val.raw col = parent r w.matrix.val.raw col := s.successorParent older r

/-- An incoming operand uses its original physical column even in a later
copy. The row below the pivot crosses from the first entry to the chosen one. -/
theorem CallSite.laterOperand (s : CallSite p d) {j r b value : Nat} (fit : j+1 ≤ d+2) (lower : r < row)
    (edge : isAncestor w.matrix.val.raw r b w.active = true) (tag : w.labels b = value) :
    let v := s.worldAt j fit
    isAncestor v.matrix.val.raw r b v.active = true ∧ v.labels b = value ∧
      ∀ path x, Attached w.matrix.val w.labels b path x → Attached v.matrix.val v.labels b path x := by
  obtain ⟨first,name,paths⟩ := s.operandAtEntry lower edge tag
  refine ⟨?_,name,paths⟩
  cases j with
  | zero => exact first
  | succ j =>
    have low : r < s.copy.maximalRow := by rw [s.atRow]; exact lower
    exact isAncestor_trans first (s.copy.first_copy_ancestor_of_lt fit (show 1 < j+1+1 by omega) low)

/-- A capture at any row uses the very same binder throughout the call,
including when additional copies separate the old and new active positions. -/
theorem CallSite.laterSavedBinder (s : CallSite p d) {j r b value : Nat} (fit : j+1 ≤ d+2)
    (edge : isAncestor w.matrix.val.raw r b p.binder = true) (tag : w.labels b = value) :
    let v := s.worldAt j fit
    isAncestor v.matrix.val.raw r b v.active = true ∧ v.labels b = value ∧
      ∀ path x, Attached w.matrix.val w.labels b path x → Attached v.matrix.val v.labels b path x := by
  have before := isAncestor_lt edge
  have beforeUse := parent_some_lt p.site.binding
  have prefixHit : isAncestor w.prepared.val.raw r b s.copy.parentColumn = true := by
    rw [s.atTarget]
    exact (isAncestor_congr_below (fun z le => w.preparedParents (Nat.le_trans le (Nat.le_of_lt beforeUse)) r)).trans edge
  have keep := s.original (Nat.lt_trans before beforeUse)
  exact ⟨prefixEdge s.copy fit (s.atTarget ▸ before) prefixHit,keep.1.trans tag,keep.2⟩

theorem CallSite.laterWidth (s : CallSite p d) {j} (fit : j+1 ≤ d+2) :
    (s.worldAt j fit).matrix.val.raw.length =
      (s.worldAt j fit).active + (d+2-j) * s.copy.blockLength := by
  change (w.prepared.val.expand (d+2)).raw.length = s.copy.copyPosition (j+1) 0 + _
  rw [s.copy.length_expand,ExpansionContext.copyPosition,ExpansionContext.copyStart,Nat.add_zero,
    show d+2+1=(j+1)+(d+2-j) by omega, Nat.add_mul]
  omega

theorem CallSite.laterRoom (s : CallSite p d) {j} (fit : j+1 ≤ d+2) :
    (s.worldAt j fit).active + (d+2-j) ≤ (s.worldAt j fit).matrix.val.raw.length := by
  rw [s.laterWidth fit]
  have width := Nat.mul_le_mul_left (d+2-j) (show 1 ≤ s.copy.blockLength from s.copy.blockLength_pos)
  exact Nat.add_le_add_left (by simpa only [Nat.mul_one] using width) _

/-- The padding chooses space before entry independently of the callee's
saved grade. The one expansion provides both the advance and its full reserve. -/
def padded {w : World} {r addr : Nat} (pivot : Pivot w r addr) (grade padding : Nat) : World :=
  (enter pivot (grade+padding)).worldAt padding (by omega)

theorem paddedBounds {w : World} {r addr : Nat} (pivot : Pivot w r addr) (grade padding : Nat) :
    let v := padded pivot grade padding
    GeneratedStrictDescent v.matrix w.matrix ∧ w.active + padding ≤ v.active ∧
      v.active + (grade+2) ≤ v.matrix.val.raw.length := by
  let s := enter pivot (grade+padding)
  have fit : padding+1 ≤ grade+padding+2 := by omega
  have shift := s.laterActive fit
  have room := s.laterRoom fit
  have positive := Nat.mul_le_mul_left padding (show 1 ≤ s.copy.blockLength from s.copy.blockLength_pos)
  simp only [Nat.mul_one] at positive
  change GeneratedStrictDescent (s.worldAt padding fit).matrix w.matrix ∧ _
  refine ⟨s.laterDown fit,?_,?_⟩
  · change _ ≤ (s.worldAt padding fit).active
    omega
  · change (s.worldAt padding fit).active + (grade+2) ≤ (s.worldAt padding fit).matrix.val.raw.length
    omega

end Item1IntrinsicGeometry
