import Z2BM4.Source.IntrinsicSevenBatch
import Z2BM4.Source.IntrinsicSourceTree

namespace Item1IntrinsicBatchSource

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var)

open Item1IntrinsicDescriptor (Tag)

open Item1IntrinsicFuelAllocation (Batch BatchRun)

open Item1IntrinsicSourceTree (Permission SourcedWith EnvSourcedWith SourcedValueWith)

variable {I : Structure sig} {V H g n : Nat} {Γ Δ : List (Tag I)}

def Checked (auth : Permission I) : {Γ Δ : List (Tag I)} → {n : Nat} → Batch I V H g Γ Δ n → Prop
  | _,_,_,.done => True
  | _,_,_,.alloc _ _ body _ _ tail => (∀ p, SourcedWith auth (body p)) ∧ Checked auth tail

theorem run {src table w w' addr} {auth : Permission I}
    {env : Item1IntrinsicStoredValue.Env (V := V) src table w w.active Γ}
    {exit : Item1IntrinsicStoredValue.Env (V := V) src table w' w'.active Δ}
    {b : Batch I V H g Γ Δ n} (ran : BatchRun H g b (@env) addr (@exit))
    (checks : Checked auth b) (old : EnvSourcedWith auth env) : EnvSourcedWith auth exit := by
  induction ran with
  | done => exact old
  | @alloc _ _ _ _ _ _ _ refs _ _ _ _ _ _ _ _ _ _ _ ih =>
    apply ih checks.2
    rintro a ⟨(_|j),hit⟩
    · cases hit
      exact SourcedValueWith.record checks.1 (fun x => old (refs.get x))
    · exact old ⟨j,hit⟩

open Item1IntrinsicSevenBatch (Bodies toBatch step)

open Item1IntrinsicDescriptor (Init Layout Code row)

open Item1IntrinsicStoredTransfers (State)

open Item1IntrinsicFuelAllocation (Chain)

open Item1IntrinsicDescriptorHeap (NameSource)

open YesMetaZFC.BMS StabilityFrame

variable {spec : Fin n → Init I} {src : NameSource I}

private theorem fromLayout (auth : Permission I) (high : V < H) (layout : Layout I V g n spec Γ Δ)
    (body : Bodies V spec) (typed : ∀ i p, SourcedWith auth (body i p)) :
    Checked auth (toBatch high layout body) := by
  induction layout with
  | nil => trivial
  | cons _ _ _ _ _ ih => exact ⟨typed 0,ih _ (fun i => typed i.succ)⟩

theorem preserves (auth : Permission I) (routing : Item1IntrinsicExpose.Routing) (q : State src V)
    (chain : Chain q.world H q.world.active q.fuel) (high : V < H)
    (rows : ∀ {a}, Var q.context a → row a < H) (room : g+1 ≤ q.fuel)
    (layout : Layout I V g n spec q.context Δ) (body : Bodies V spec) (after : Code I V Δ g)
    (typed : ∀ i p, SourcedWith auth (body i p)) (next : SourcedWith auth after)
    (old : EnvSourcedWith auth q.env) :
    let out := (step routing q chain high rows room layout body after).out
    SourcedWith auth out.pc.2 ∧ EnvSourcedWith auth out.env := by
  let f := Item1IntrinsicFuelAllocation.fork routing q.env q.history (chain.take room)
    (Nat.zero_lt_of_lt high) rows n 0
  let out := (toBatch high layout body).execute f.nextEnv f.reserve q.nextAddress
  refine ⟨next,run out.trace (fromLayout auth high layout body typed) ?_⟩
  intro a x
  rw [f.values x]
  exact old x

end Item1IntrinsicBatchSource
