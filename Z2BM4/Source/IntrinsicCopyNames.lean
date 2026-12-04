import Z2BM4.Source.IntrinsicDescriptorHeap
import Z2BM4.Source.RankedReference

namespace Item1IntrinsicCopyNames

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicQuantified (N S Ty mem kont)

open Item1IntrinsicCode (Var Vars)

open Item1IntrinsicDescriptor (Tag Param args row Code Ordinary)

variable {I : Structure sig}

structure Renaming (I : Structure sig) where
  setName : I.Carrier S → I.Carrier S
  undo : I.Carrier S → I.Carrier S
  undoName : ∀ x, undo (setName x) = x
  nameUndo : ∀ x, setName (undo x) = x

namespace Renaming

variable (σ : Renaming I)

def forward : (s : sig.SortSymbol) → I.Carrier s → I.Carrier s
  | .num,x => x
  | .set,x => σ.setName x

def backward : (s : sig.SortSymbol) → I.Carrier s → I.Carrier s
  | .num,x => x
  | .set,x => σ.undo x

theorem backward_forward {s} (x : I.Carrier s) : σ.backward s (σ.forward s x) = x := by
  cases s with
  | num => rfl
  | set => exact σ.undoName _

theorem forward_backward {s} (x : I.Carrier s) : σ.forward s (σ.backward s x) = x := by
  cases s with
  | num => rfl
  | set => exact σ.nameUndo _

def ty : {r : Nat} → Ty I r → Ty I r
  | _,.bot => .bot
  | _,.mem n x => .mem n (σ.setName x)
  | _,.eqv a b => .eqv (σ.forward _ a) (σ.forward _ b)
  | _,.kont a => .kont (ty a)
  | _,.proc a b => .proc (ty a) (ty b)
  | _,.all s a => .all s (fun x => ty (a (σ.backward _ x)))

def tag : Tag I → Tag I
  | .base ⟨r,a⟩ => .base ⟨r,σ.ty a⟩
  | .marker x r D => .marker (σ.setName x) r (fun n => σ.ty (D n))

theorem rowTag (a : Tag I) : row (σ.tag a) = row a := by cases a <;> rfl

theorem ordinary {a : Tag I} (h : Ordinary a) : Ordinary (σ.tag a) := by
  cases a with
  | marker => exact h
  | base a => obtain ⟨r,a⟩ := a; cases a <;> exact h

def outParam : (a : Tag I) → Param a → Param (σ.tag a)
  | .base ⟨_,.bot⟩,p | .base ⟨_,.kont _⟩,p | .base ⟨_,.proc ..⟩, p => p
  | .base ⟨_,.mem ..⟩,p | .marker ..,p => nomatch p
  | .base ⟨_,.eqv x y⟩,p => ⟨fun h => p.down (by
      have := congrArg (σ.backward _) h
      exact (σ.backward_forward x).symm.trans (this.trans (σ.backward_forward y)))⟩
  | .base ⟨_,.all s _⟩,p => σ.forward s p

def inParam : (a : Tag I) → Param (σ.tag a) → Param a
  | .base ⟨_,.bot⟩,p | .base ⟨_,.kont _⟩,p | .base ⟨_,.proc ..⟩, p => p
  | .base ⟨_,.mem ..⟩,p | .marker ..,p => nomatch p
  | .base ⟨_,.eqv _ _⟩,p => ⟨fun h => p.down (congrArg (σ.forward _) h)⟩
  | .base ⟨_,.all s _⟩,p => σ.backward s p

theorem outArgs (a : Tag I) (p : Param a) : (args a p).map σ.tag = args (σ.tag a) (σ.outParam a p) := by
  cases a with
  | marker => exact nomatch p
  | base a =>
    obtain ⟨r,a⟩ := a
    cases a with
    | mem => exact nomatch p
    | bot | kont | proc | eqv => rfl
    | all s f =>
      change I.Carrier s at p
      change [_] = [Tag.base (kont ⟨_,σ.ty (f (σ.backward s (σ.forward s p)))⟩)]
      rw [σ.backward_forward]
      rfl

theorem inArgs (a : Tag I) (p : Param (σ.tag a)) :
    (args a (σ.inParam a p)).map σ.tag = args (σ.tag a) p := by
  cases a with
  | marker => exact nomatch p
  | base a =>
    obtain ⟨r,a⟩ := a
    cases a with
    | mem => exact nomatch p
    | bot | kont | proc | eqv | all => rfl

def var {Γ t} (v : Var Γ t) : Var (Γ.map σ.tag) (σ.tag t) :=
  ⟨v.index,by simp [List.getElem?_map,v.slot]⟩

def vars {Γ} : {Δ : List (Tag I)} → Vars Γ Δ → Vars (Γ.map σ.tag) (Δ.map σ.tag)
  | _,.nil => .nil
  | _,.cons v vs => .cons (σ.var v) (vars vs)

def initSpec (s : Item1IntrinsicDescriptor.Init I) : Item1IntrinsicDescriptor.Init I :=
  ⟨σ.tag s.target,s.caps.map σ.tag,s.grade⟩

noncomputable def layout {V g n spec Γ Δ} (l : Item1IntrinsicDescriptor.Layout I V g n spec Γ Δ) :
    Item1IntrinsicDescriptor.Layout I V g n (fun i => σ.initSpec (spec i)) (Γ.map σ.tag) (Δ.map σ.tag) := by
  induction l with
  | nil => exact .nil
  | cons fits kind paid refs tail ih =>
    exact .cons (by simpa only [initSpec, σ.rowTag] using fits) (σ.ordinary kind) paid (σ.vars refs) ih

/-- Includes the bound set-name slot of every future universal and fresh-name
branch. All local grades and the row cap are preserved. -/
noncomputable def code {V Γ d} (c : Code I V Γ d) : Code I V (Γ.map σ.tag) d := by
  induction c with
  | @call Γ d t fits f p xs =>
    exact .call (by simpa only [σ.rowTag] using fits) (σ.var f) (σ.outParam t p) (σ.outArgs t p ▸ σ.vars xs)
  | @alloc Γ Δ t d e grade fits ord refs body next ih after =>
    refine .alloc grade (by simpa only [σ.rowTag] using fits) (σ.ordinary ord) (σ.vars refs) ?_ after
    intro p
    simpa only [List.map_append,σ.inArgs] using ih (σ.inParam t p)
  | allocBatch grade spec l body next ih after =>
    refine .allocBatch grade (fun i => σ.initSpec (spec i)) (σ.layout l) ?_ after
    intro i p
    have h := ih i (σ.inParam (spec i).target p)
    rw [List.map_append, σ.inArgs (spec i).target p] at h
    exact h
  | fresh r D fits next ih =>
    refine .fresh r (fun n => σ.ty (D n)) fits ?_
    intro Y
    have result := ih (σ.undo Y)
    change Code I _ (.marker (σ.setName (σ.undo Y)) r (fun n => σ.ty (D n)) :: _) _ at result
    rw [σ.nameUndo] at result
    exact result
  | pack fits n m v next after =>
    exact .pack fits n (σ.var m) (σ.var v) after
  | unpack fits n m t k =>
    exact .unpack fits n (σ.var m) (σ.var t) (σ.var k)
  | first Y _ ih => exact .first (σ.setName Y) ih
  | next R x token _ ih => exact .next R x (σ.var token) ih

open Item1IntrinsicCode (Closure)

open Item1IntrinsicDescriptor (signature)

/-- Reinstantiate a concrete saved closure under the renamed types of all
its captures and incoming arguments. The logical addresses and grade persist. -/
noncomputable def record {V Δ t} (c : Closure (signature I V) Δ t) :
    Closure (signature I V) (Δ.map σ.tag) (σ.tag t) where
  captured := c.captured.map σ.tag
  slots := σ.vars c.slots
  grade := c.grade
  body p := by
    let old := c.body (σ.inParam t p)
    refine ⟨old.1,?_⟩
    have body : Code I V (List.map σ.tag (List.append (args t (σ.inParam t p)) c.captured)) old.1 := σ.code old.2
    erw [List.map_append,σ.inArgs t p] at body
    exact body

end Renaming

open YesMetaZFC.BMS Item1IntrinsicDescriptorHeap

open Item1RankedReference (copyColumn)

private def swapBlocks (start width i : Nat) : Nat :=
  if i < start then i else if i < start + width then i + width
  else if i < start + width + width then i - width else i

private theorem swapTwice (start width i : Nat) : swapBlocks start width (swapBlocks start width i) = i := by
  unfold swapBlocks
  split <;> (repeat' split) <;> omega

private noncomputable def extend (src : NameSource I) (p : Nat → Nat) (X : I.Carrier S) : I.Carrier S := by
  classical
  exact if found : ∃ i, src.name i = X then src.name (p found.choose) else X

private theorem extendAt (src : NameSource I) (p : Nat → Nat) (i : Nat) :
    extend src p (src.name i) = src.name (p i) := by
  classical
  have found : ∃ j, src.name j = src.name i := ⟨i,rfl⟩
  simp only [extend,dif_pos found,src.injective found.choose_spec]

private theorem extendTwice (src : NameSource I) (p : Nat → Nat) (inv : ∀ i, p (p i) = i) (X : I.Carrier S) :
    extend src p (extend src p X) = X := by
  classical
  by_cases h : ∃ i, src.name i = X
  · obtain ⟨i,rfl⟩ := h
    rw [extendAt,extendAt,inv]
  · have fixed : extend src p X = X := by simp [extend,h]
    rw [fixed,fixed]

/-- On the original live prefix this permutation transports each name
i+1 to the name of column i in the first copied block. -/
noncomputable def copyNames {a : ValidArray} (src : NameSource I) (c : ExpansionContext a) : Renaming I :=
  let p := swapBlocks (c.parentColumn+1) c.blockLength
  let e := extend src p
  ⟨e,e,extendTwice src p (fun i => swapTwice _ _ i),extendTwice src p (fun i => swapTwice _ _ i)⟩

/-- On every supplied index the permutation exchanges two adjacent blocks
and fixes the remaining indices. This also specifies the inverse. -/
theorem copyNames_index {a : ValidArray} (src : NameSource I) (c : ExpansionContext a) (i : Nat) :
    (copyNames src c).setName (src.name i) = src.name
      (if i < c.parentColumn+1 then i else if i < c.parentColumn+1+c.blockLength then i+c.blockLength
       else if i < c.parentColumn+1+c.blockLength+c.blockLength then i-c.blockLength else i) :=
  extendAt src _ i

theorem copyNames_outside {a : ValidArray} (src : NameSource I) (c : ExpansionContext a) (X : I.Carrier S)
    (out : ∀ i, X ≠ src.name (i+1)) : (copyNames src c).setName X = X := by
  classical
  change extend src _ X = X
  by_cases h : ∃ i, src.name i = X
  · obtain ⟨i,rfl⟩ := h
    cases i with
    | zero => rw [extendAt]; simp [swapBlocks]
    | succ i => exact (out i rfl).elim
  · simp [extend,h]

theorem copyNames_column {a : ValidArray} (src : NameSource I) (c : ExpansionContext a) {i}
    (live : i < c.lastIndex) :
    (copyNames src c).setName (src.name (i+1)) = src.name (copyColumn c 1 i + 1) := by
  change extend src _ _ = _
  rw [extendAt]; apply congrArg src.name
  have order : c.parentColumn < c.lastIndex := by
    have := c.blockLength_pos
    unfold ExpansionContext.blockLength at this
    omega
  by_cases h : i < c.parentColumn
  · simp [swapBlocks,copyColumn,h]
  · have h₁ : ¬ i+1 < c.parentColumn+1 := by omega
    have h₂ : i+1 < c.parentColumn+1+c.blockLength := by unfold ExpansionContext.blockLength; omega
    unfold swapBlocks
    rw [if_neg h₁,if_pos h₂]
    simp only [copyColumn,if_neg h,ExpansionContext.copyPosition,ExpansionContext.copyStart,Nat.one_mul]
    omega

namespace Renaming

open Item1IntrinsicQuantified (readTy)

variable (σ : Renaming I) {B F : SortContext sig}

def env (η : Env I B F) : Env I B F :=
  ⟨fun {s} x => σ.forward s (η.boundVal x),fun {s} x => σ.forward s (η.freeVal x)⟩

private theorem push (η : Env I B F) {s} (x : I.Carrier s) :
    σ.env (η.pushBound (σ.backward s x)) = (σ.env η).pushBound x := by
  apply Env.ext
  · intro t v; cases v with
    | here => exact σ.forward_backward x
    | there => rfl
  · intro t v; rfl

private def values : {ss : List sig.SortSymbol} → Values I.Carrier ss → Values I.Carrier ss
  | _,.nil => .nil
  | _,.cons x xs => .cons (σ.forward _ x) (values xs)

private theorem numeric : (f : sig.FuncSymbol) → (vs : Values I.Carrier (sig.funcDomain f)) →
    σ.values vs = vs
  | .zero,.nil | .succ,.cons _ .nil | .add,.cons _ (.cons _ .nil) | .mul,.cons _ (.cons _ .nil) => rfl

mutual
private theorem term (η : Env I B F) {s} (t : Term sig B F s) :
    t.eval (σ.env η) = σ.forward s (t.eval η) := by
  cases t with
  | bvar | fvar => rfl
  | app f xs =>
    change I.funcInterp f (xs.eval (σ.env η)) = I.funcInterp f (xs.eval η)
    rw [arguments η xs,numeric]
private theorem arguments (η : Env I B F) {ss} (xs : Arguments sig B F ss) :
    xs.eval (σ.env η) = σ.values (xs.eval η) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    change Values.cons (x.eval (σ.env η)) (xs.eval (σ.env η)) = .cons _ _
    rw [term η x,arguments η xs]
end

private def atom : Values I.Carrier [N,S] → Ty I 0
  | .cons n (.cons X .nil) => .mem n X

private theorem renamedAtom : (vs : Values I.Carrier [N,S]) → σ.ty (atom vs) = atom (σ.values vs)
  | .cons _ (.cons _ .nil) => rfl

/-- A source formula's entire public interface is equivariant in the names
of its free parameters, including quantification over all future names. -/
theorem publicType (a : Formula sig B F) (η : Env I B F) :
    σ.ty (readTy a η) = readTy a (σ.env η) := by
  induction a with
  | falsum | truth => rfl
  | equal x y =>
    change Ty.eqv (σ.forward _ (x.eval η)) (σ.forward _ (y.eval η)) = .eqv _ _
    rw [σ.term η x,σ.term η y]
  | rel r vs =>
    change σ.ty (atom (vs.eval η)) = atom (vs.eval (σ.env η))
    rw [σ.arguments η vs,σ.renamedAtom]
  | neg _ ih => simp only [readTy,ty,ih] <;> rfl
  | imp _ _ l r | conj _ _ l r | disj _ _ l r | iff _ _ l r => simp only [readTy,ty,l,r] <;> rfl
  | forallE s a ih =>
    change Ty.all s (fun x => σ.ty (readTy a (η.pushBound (σ.backward s x)))) = .all s _
    apply congrArg (Ty.all s)
    funext x; rw [ih,σ.push]
  | existsE s a ih =>
    change Ty.proc (.all s (fun x => .proc (σ.ty (readTy a (η.pushBound (σ.backward s x)))) .bot)) .bot = _
    have eq : (fun x => σ.ty (readTy a (η.pushBound (σ.backward s x)))) =
        (fun x => readTy a ((σ.env η).pushBound x)) := by funext x; rw [ih,σ.push]
    exact congrArg (fun f => Ty.proc (.all s (fun x => .proc (f x) .bot)) .bot) eq

theorem fixedPublicType (a : Formula sig B F) (η : Env I B F)
    (bound : ∀ v : Variable B S, σ.setName (η.boundVal v) = η.boundVal v)
    (free : ∀ v : Variable F S, σ.setName (η.freeVal v) = η.freeVal v) :
    σ.ty (readTy a η) = readTy a η := by
  have unchanged : σ.env η = η := by
    apply Env.ext
    · intro s v; cases s with | num => rfl | set => exact bound v
    · intro s v; cases s with | num => rfl | set => exact free v
  rw [σ.publicType,unchanged]

end Renaming

end Item1IntrinsicCopyNames
