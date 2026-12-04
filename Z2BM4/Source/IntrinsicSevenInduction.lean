import Z2BM4.Source.IntrinsicSourceTree
import Z2BM4.Source.PeirceQuantifiedInduction

namespace Item1IntrinsicSevenInduction

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var Vars)

open Item1IntrinsicQuantified (N S mem kont proc univ neg pair bot read)

open Item1IntrinsicDescriptor (Code row Param args Ordinary)

open Item1IntrinsicSourceTree (Sourced)


variable [names : NameInterpretation]

local notation "I" => nameStructure names

abbrev T := Item1IntrinsicQuantified.Tag I

abbrev Tag := Item1IntrinsicDescriptor.Tag I

abbrev B (t : T) : Tag := .base t

abbrev Out (V : Nat) (Γ : List Tag) (d : Nat) :=
  {c : Code I V Γ d // Sourced c}

abbrev Token (X : names.Names) (i : Nat) : T := mem i X

abbrev Arrow (X : names.Names) (i : Nat) := proc (Token X i) (Token X (i+1))

abbrev Steps (X : names.Names) : T := univ N 2 (fun i => (Arrow X i).2)

abbrev AllTokens (X : names.Names) : T := univ N 0 (fun n => (Token X n).2)

abbrev Premise (X : names.Names) := pair (Token X 0) (Steps X)

abbrev Result (X : names.Names) := proc (Premise X) (AllTokens X)

abbrev Induction : T := univ S 9 (fun X => (Result X).2)

private def save {Γ Δ : List Tag} {V d e : Nat} {t : Tag} (grade : e ≤ d)
    (cap : row t ≤ V) (kind : Ordinary t) (refs : Vars Γ Δ)
    (body : ∀ p : Param t, Out V (args t p ++ Δ) e) (next : Out V (t::Γ) d) : Out V Γ (d+1) :=
  ⟨.alloc grade cap kind refs (fun p => (body p).1) next.1,fun p => (body p).2,next.2⟩

private def call {Γ V d} {t : Tag} (cap : row t ≤ V) (f : Var Γ t) (p : Param t)
    (xs : Vars Γ (args t p)) : Out V Γ d := ⟨.call cap f p xs,trivial⟩

private def returnAt {Γ V d} {a : T} (cap : (kont a).1 ≤ V)
    (k : Var Γ (B (kont a))) (x : Var Γ (B a)) : Out V Γ d :=
  call (t := B (kont a)) cap k () (.cons x .nil)

private def applyAt {Γ V d} {a b : T} (cap : (proc a b).1 ≤ V)
    (f : Var Γ (B (proc a b))) (x : Var Γ (B a)) (k : Var Γ (B (kont b))) : Out V Γ d :=
  call (t := B (proc a b)) cap f () (.cons x (.cons k .nil))

/-- The future token is the first formal argument. Its handler specializes
the user's successor and supplies the saved continuation for the next token. -/
def forward {V} (wide : 4 ≤ V) (X : names.Names) (i : Nat) :
    Out V [B (Token X i), B (Steps X), B (kont (Token X (i+1)))] 1 := by
  apply save (t := B (kont (Arrow X i))) (e := 0) (by decide) (by change 3 ≤ V; omega) trivial
    (.cons .newest (.cons (⟨2,rfl⟩ : Var _ (B (kont (Token X (i+1))))) .nil))
  · intro _
    exact applyAt (a := Token X i) (b := Token X (i+1)) (by change 2 ≤ V; omega)
      .newest ⟨1,rfl⟩ ⟨2,rfl⟩
  · exact call (t := B (Steps X)) wide ⟨2,rfl⟩ i (.cons .newest .nil)

/-- A telescope lists the numeral-indexed callbacks in allocation order.
Each body is callable with its captures and a new token at its own saved grade. -/
structure Block (V : Nat) (Γ : List Tag) (n : Nat) where
  target : List Tag
  spec : Fin n → Item1IntrinsicDescriptor.Init I
  layout : Item1IntrinsicDescriptor.Layout I V 1 n spec Γ target
  body : (j : Fin n) → (p : Param (spec j).target) → Out V (args (spec j).target p ++ (spec j).caps) (spec j).grade
  deliver : Out V target 1

/-- The final handler is supplied by the caller. Each earlier one captures
the successor procedure and the handler at the next index. -/
def plan {V} (wide : 4 ≤ V) (X : names.Names) (n : Nat) {Γ : List Tag}
    (base : Var Γ (B (Token X 0))) (step : Var Γ (B (Steps X)))
    (k : Var Γ (B (kont (Token X n)))) : Block V Γ n :=
  match n with
  | 0 => ⟨Γ,Fin.elim0,.nil,(fun j => Fin.elim0 j),returnAt (by change 1 ≤ V; omega) k base⟩
  | i+1 =>
    let t := B (kont (Token X i))
    let tail := plan wide X i base.weaken step.weaken (Var.newest (A := t))
    let spec : Fin (i+1) → Item1IntrinsicDescriptor.Init I :=
      Fin.cases ⟨t, B (Steps X) :: B (kont (Token X (i+1))) :: List.nil, 1⟩ tail.spec
    let refs := Vars.cons step (.cons k .nil)
    ⟨tail.target,spec,.cons (by change 1 ≤ V; omega) (by change True; trivial) (by change 1 ≤ 1; decide)
        (by simpa [spec] using refs) (by simpa [spec] using tail.layout),by
      intro j
      refine Fin.cases ?_ (fun l => ?_) j
      · intro p; exact forward wide X i
      · simpa [spec] using tail.body l,tail.deliver⟩

/-- Emit a single allocation instruction at grade two, uniformly over the
number of callbacks. The body of each initializer is part of the instruction. -/
def emit {V Γ n} (block : Block V Γ n) : Out V Γ 2 :=
  ⟨.allocBatch (Nat.le_refl 1) block.spec block.layout (fun i p => (block.body i p).1) block.deliver.1,
    fun i p => (block.body i p).2,block.deliver.2⟩

private def build {V} (wide : 20 ≤ V) (X : names.Names) :
    Out V [B (Premise X),B (kont (AllTokens X))] 7 := by
  let A := Token X 0
  let T := Steps X
  let U := AllTokens X
  let F := proc A (neg T)
  apply save (t := B F) (e := 4) (by decide) (by change 7 ≤ V; omega) trivial
    (.cons (⟨1,rfl⟩ : Var _ (B (kont U))) .nil)
  · intro _
    change Out V [B A,B (kont (neg T)), B (kont U)] 4
    apply save (t := B (neg T)) (e := 3) (by decide) (by change 5 ≤ V; omega) trivial
      (.cons (⟨0,rfl⟩ : Var _ (B A)) (.cons (⟨2,rfl⟩ : Var _ (B (kont U))) .nil))
    · intro _
      change Out V [B T,B (kont bot),B A,B (kont U)] 3
      apply save (t := B U) (e := 2) (by decide) (by change 2 ≤ V; omega) trivial
        (.cons (⟨2,rfl⟩ : Var _ (B A)) (.cons (⟨0,rfl⟩ : Var _ (B T)) .nil))
      · intro n
        change Out V [B (kont (Token X n)),B A,B T] 2
        exact emit (plan (by omega) X n ⟨1,rfl⟩ ⟨2,rfl⟩ .newest)
      · exact returnAt (a := U) (by change 3 ≤ V; omega) ⟨4,rfl⟩ .newest
    · exact returnAt (a := neg T) (by change 6 ≤ V; omega) ⟨2,rfl⟩ .newest
  · apply save (t := B (kont bot)) (e := 0) (by decide) (by change 1 ≤ V; omega) trivial .nil
    · intro _; exact call (t := B bot) (Nat.zero_le _) .newest () .nil
    · exact applyAt (a := F) (b := bot) (by change 8 ≤ V; omega) ⟨2,rfl⟩ ⟨1,rfl⟩ .newest

def schema {V d Γ} (wide : 20 ≤ V) (room : 20 ≤ d)
    (k : Var Γ (B (kont Induction))) : Out V Γ d := by
  cases d with
  | zero => omega
  | succ d =>
    apply save (t := B Induction) (e := 9) (by omega) (by change 11 ≤ V; omega) trivial .nil
    · intro X
      change Out V [B (kont (Result X))] 9
      apply save (t := B (Result X)) (e := 7) (by decide) (by change 9 ≤ V; omega) trivial .nil
      · intro _; exact build wide X
      · exact returnAt (a := Result X) (by change 10 ≤ V; omega) ⟨1,rfl⟩ .newest
    · exact returnAt (a := Induction) (by change 12 ≤ V; omega) k.weaken .newest

theorem sourceType {F} (η : Env I [] F) :
    read (Formula.fromSentence (free := F) Item1PeirceQuantifiedInduction.sentence) η = Induction := by
  cases F <;> rfl

def source {F} (η : Env I [] F) {V d Γ} (wide : 20 ≤ V) (room : 20 ≤ d)
    (k : Var Γ (B (kont (read (Formula.fromSentence (free := F) Item1PeirceQuantifiedInduction.sentence) η)))) :
    Out V Γ d := schema wide room ((sourceType η) ▸ k)

end Item1IntrinsicSevenInduction
