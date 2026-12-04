import Z2BM4.Source.Extensionality
import Z2BM4.Source.StructuralExample
import Z2BM4.Source.TokenSource
import Z2BM4.Source.Foundation.Logic.FirstOrder.Derivation.Substitution.Semantics
import Z2BM4.Source.Foundation.Logic.FirstOrder.Metatheory.Quantifier.Closure

namespace Item1SchemaChallenge

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

open Item1TokenSource Item1TokenSource.Source

open Item1StructuralExample (SortName)

inductive Func | zero | succ | add | mul

abbrev sig : Signature where
  SortSymbol := SortName
  FuncSymbol := Func
  RelSymbol := Unit
  funcDomain | .zero => [] | .succ => [.num] | .add | .mul => [.num,.num]
  funcCodomain _ := .num
  relDomain _ := [.num,.set]

private abbrev N := SortName.num

private abbrev S := SortName.set

private abbrev NT (B F : SortContext sig) := FirstOrder.Term sig B F N

private abbrev zero {B F} : NT B F := FirstOrder.Term.app (σ := sig) .zero .nil

private abbrev suc {B F} (x : NT B F) : NT B F := FirstOrder.Term.app (σ := sig) .succ (.cons x .nil)

private abbrev add {B F} (x y : NT B F) : NT B F := FirstOrder.Term.app (σ := sig) .add (.cons x (.cons y .nil))

private abbrev mul {B F} (x y : NT B F) : NT B F := FirstOrder.Term.app (σ := sig) .mul (.cons x (.cons y .nil))

private abbrev mem : Item1Comprehension.Membership sig N S := ⟨(),rfl⟩

def language : Item1Extensionality.Language sig N S where
  rel := ()
  arity := rfl
  distinct := by decide
  functions f := by cases f <;> decide
  relations r ne := (ne (Subsingleton.elim ..)).elim

private abbrev allN {B F} (φ : Formula sig (N::B) F) : Formula sig B F := .forallE N φ

private def nonzero : Sentence sig := allN (.neg (.equal (suc (.bvar .here)) zero))

private def injective : Sentence sig := allN (allN (.imp
  (.equal (suc (.bvar (.there .here))) (suc (.bvar .here))) (.equal (.bvar (.there .here)) (.bvar .here))))

private def predecessor : Sentence sig := allN (.disj (.equal (.bvar .here) zero)
  (.existsE N (.equal (.bvar (.there .here)) (suc (.bvar .here)))))

private def addZero : Sentence sig := allN (.equal (add (.bvar .here) zero) (.bvar .here))

private def addSucc : Sentence sig := allN (allN (.equal (add (.bvar (.there .here)) (suc (.bvar .here)))
  (suc (add (.bvar (.there .here)) (.bvar .here)))))

private def mulZero : Sentence sig := allN (.equal (mul (.bvar .here) zero) zero)

private def mulSucc : Sentence sig := allN (allN (.equal (mul (.bvar (.there .here)) (suc (.bvar .here)))
  (add (mul (.bvar (.there .here)) (.bvar .here)) (.bvar (.there .here)))))

private abbrev next : NT [N,S] [] := suc (.bvar .here)

/-- Set and number parameters, and all quantifiers, are allowed in the
comprehension body. Membership is the sole relation symbol. -/
inductive Z2 : Theory sig where
  | nonzero : Z2 nonzero
  | injective : Z2 injective
  | predecessor : Z2 predecessor
  | addZero : Z2 addZero
  | addSucc : Z2 addSucc
  | mulZero : Z2 mulZero
  | mulSucc : Z2 mulSucc
  | extensionality : Z2 (Item1Extensionality.extensionality language)
  | induction : Z2 (inductionSentence mem zero next)
  | comprehension {F} (a : OpenFormula sig (N::F)) :
      Z2 (Metatheory.Formula.forall_close (Item1Comprehension.comprehension mem a))

/-- Numerical induction uses ordinary naturals. Set parameters can range over
any inhabited name type, with membership implemented by tokens. -/
class NameInterpretation where
  Names : Type
  defaultName : Names
  membership : Nat → Names → Prop

instance (priority := low) standardNames : NameInterpretation where
  Names := Nat → Prop
  defaultName := fun _ => False
  membership := fun n X => X n

private abbrev NameCarrier (a : NameInterpretation) : Item1StructuralExample.SortName → Type
  | .num => Nat
  | .set => a.Names

abbrev nameStructure (a : NameInterpretation) : Structure sig where
  Carrier := NameCarrier a
  nonempty | .num => ⟨0⟩ | .set => ⟨a.defaultName⟩
  funcInterp | .zero, .nil => 0 | .succ, .cons n .nil => n+1
             | .add, .cons n (.cons k .nil) => n+k
             | .mul, .cons n (.cons k .nil) => n*k
  relInterp | (), .cons n (.cons X .nil) => a.membership n X

/-- The ordinary full model used to apply Hilbert soundness to an order
proof. Its set domain contains every predicate on the natural numbers. -/
abbrev fullModel : Structure sig := nameStructure standardNames

private theorem standardClose {F : SortContext sig} (a : OpenFormula sig F)
    (all : ∀ η : Env fullModel [] F, a.satisfies η) :
    (Metatheory.Formula.forall_close a).satisfies (Env.empty (M := fullModel)) := by
  induction F with
  | nil => exact all Env.empty
  | cons s F ih =>
    rw [Metatheory.Formula.forall_close_cons]
    exact ih _ (fun η => (Formula.satisfies_forallFreeTop η a).mpr (fun x => all (η.pushFree x)))

/-- Every schema instance holds, including a comprehension body with bound
set quantifiers and arbitrary free number and set parameters. -/
theorem fullModel_models : Theory.Models fullModel Z2 := by
  intro ax law
  cases law with
  | nonzero => exact Nat.succ_ne_zero
  | injective => exact fun _ _ eq => Nat.succ.inj eq
  | predecessor =>
    rintro (_ | n)
    · exact .inl rfl
    · exact .inr ⟨n,rfl⟩
  | addZero => exact Nat.add_zero
  | addSucc => exact Nat.add_succ
  | mulZero => exact Nat.mul_zero
  | mulSucc => exact Nat.mul_succ
  | extensionality =>
    exact fun P Q same => funext fun x => propext (same x)
  | induction =>
    intro P premise n
    exact Nat.rec premise.1 premise.2 n
  | @comprehension F a =>
    apply standardClose
    intro η
    let P : Nat → Prop := fun n => a.satisfies (η.pushFree (sort := N) n)
    refine ⟨P,?_⟩
    intro n
    let ν := (η.pushBound (sort := S) P).pushBound (sort := N) n
    simp only [Formula.satisfies]
    rw [Formula.satisfies_substitute]
    change a.satisfies (η.pushFree n) ↔ a.satisfies (ν.pullback _)
    apply Iff.of_eq
    apply congrArg (fun e : Env fullModel [] (N::F) => a.satisfies e)
    apply Env.ext
    · intro _ v; cases v
    · intro _ v; cases v <;> rfl

end Item1SchemaChallenge
