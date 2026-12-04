import Z2BM4.Source.IntrinsicSourceTree
import Z2BM4.Source.IntrinsicStoredTransfers

namespace Item1IntrinsicSourceTransfer

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var Vars)

open Item1IntrinsicDescriptor (Param args)

open Item1IntrinsicDescriptorHeap (NameSource Token)

open Item1IntrinsicDeclarationHistory (Directory)

open Item1IntrinsicStoredTransfers (State appendEnv)

open Item1IntrinsicGeometry (World)

open Item1IntrinsicStoredValue (Ref)

open Item1IntrinsicSourceTree (SourcedWith SourcedValueWith EnvSourcedWith Permission Permits)

open Item1IntrinsicQuantified (kont S)

open Item1IntrinsicTokenOrigin (External)

variable {I : Structure sig} {V : Nat} {src : NameSource I} {table : Directory I} {w : World}

private theorem appendSourced {ep Γ Δ}
    (l : Item1IntrinsicStoredValue.Env (V := V) src table w ep Γ)
    (r : Item1IntrinsicStoredValue.Env (V := V) src table w ep Δ)
    {ok : Permission I} (left : EnvSourcedWith ok l) (right : EnvSourcedWith ok r) : EnvSourcedWith ok (appendEnv (@l) (@r)) := by
  induction Γ with
  | nil => exact right
  | cons a Γ ih =>
    rintro b ⟨(_|i),tag⟩
    · cases tag; exact left .newest
    · exact ih (fun x => l x.weaken) (fun x => left x.weaken) ⟨i,tag⟩

theorem callWith {ok : Permission I} (routing : Item1IntrinsicExpose.Routing) (q : State src V) {t}
    (f : Var q.context t) (p : Param t) (xs : Vars q.context (args t p)) (known : EnvSourcedWith ok q.env) :
    let out := (Item1IntrinsicStoredTransfers.call routing q f p xs).out
    SourcedWith ok out.pc.2 ∧ EnvSourcedWith ok out.env := by
  refine ⟨(known f).body p,?_⟩
  apply appendSourced
  · exact fun x => known (xs.get x)
  · exact fun x => (known f).child x

private theorem retype {ok : Permission I} {ep a b} (eq : a=b) (v : Ref (V := V) src table w ep a)
    (known : SourcedValueWith ok v.value) : SourcedValueWith ok ((eq ▸ v : Ref _ _ _ _ b).value) := by
  cases eq; exact known

private theorem unpackTransport {ok : Permission I} (routing : Item1IntrinsicExpose.Routing) (q : State src V)
    {Y r D n} (wide : r+2 ≤ V) (m : Var q.context (.marker Y r D)) (t : Var q.context (Token n Y))
    (k : Var q.context (.base (kont ⟨r,D n⟩))) (transport : ∀ {a : ValidArray} (c : ExpansionContext a) Z query, ok Z query → ok ((Item1IntrinsicCopyNames.copyNames src c).setName Z) query)
    (known : EnvSourcedWith ok q.env) :
    let out := (Item1IntrinsicStoredTransfers.openToken routing q wide m t k).out
    SourcedWith ok out.pc.2 ∧ EnvSourcedWith ok out.env := by
  let token := q.env t
  let key := q.env m
  let field := Item1IntrinsicStoredLookup.read token key.valid.shape.2 key.valid.shape.1
  have payload : SourcedValueWith ok field.payload.value := (known t).child _
  refine ⟨True.intro,?_⟩
  rintro a ⟨(_|(_|i)),tag⟩
  · cases tag; exact known k
  · cases tag; apply retype; exact payload.rename _ _ (transport _)
  · contradiction

theorem unpackWith (routing : Item1IntrinsicExpose.Routing) (q : State src V)
    {Y r D n} (wide : r+2 ≤ V) (m : Var q.context (.marker Y r D)) (t : Var q.context (Token n Y))
    (k : Var q.context (.base (kont ⟨r,D n⟩))) (P : I.Carrier S) (away : External src P) (R : Item1IntrinsicSourceTree.Comparison I)
    (known : EnvSourcedWith (Permits P R) q.env) :
    let out := (Item1IntrinsicStoredTransfers.openToken routing q wide m t k).out
    SourcedWith (Permits P R) out.pc.2 ∧ EnvSourcedWith (Permits P R) out.env :=
  unpackTransport routing q wide m t k (fun c => Permits.copy src c away) known

end Item1IntrinsicSourceTransfer
