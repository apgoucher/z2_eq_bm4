import Z2BM4.Source.IntrinsicFundedBatch

namespace Item1IntrinsicSevenBatch

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicDescriptor (Init Layout Tag Code row Param args)

open Item1IntrinsicFuelAllocation (Batch Chain)

open Item1IntrinsicStoredTransfers (State Step)

open Item1IntrinsicDescriptorHeap (NameSource)

open Item1IntrinsicStoredFuel (EnvFunded)

open Item1IntrinsicCode (Var)

variable {I : Structure sig} {V H g n : Nat} {Γ Δ : List (Tag I)} {spec : Fin n → Init I}

abbrev Bodies (V : Nat) (spec : Fin n → Init I) :=
  (i : Fin n) → (p : Param (spec i).target) →
    Code I V (args (spec i).target p ++ (spec i).caps) (spec i).grade

noncomputable def toBatch (high : V < H) (layout : Layout I V g n spec Γ Δ)
    (body : Bodies V spec) : Batch I V H g Γ Δ n := by
  induction layout with
  | nil => exact .done
  | cons fits kind paid refs _ tail =>
    exact .alloc kind refs (body 0) (Nat.lt_of_le_of_lt fits high) paid
      (tail (fun i => body i.succ))

variable {src : NameSource I}

/-- Enter the declared continuation after physically allocating the entire
telescope. The second endpoint has the declared grade even for an empty batch. -/
noncomputable def step (routing : Item1IntrinsicExpose.Routing) (q : State src V)
    (chain : Chain q.world H q.world.active q.fuel) (high : V < H)
    (rows : ∀ {a}, Var q.context a → row a < H) (room : g+1 ≤ q.fuel)
    (layout : Layout I V g n spec q.context Δ) (body : Bodies V spec)
    (after : Code I V Δ g) : Step q := by
  let f := Item1IntrinsicFuelAllocation.fork routing q.env q.history (chain.take room) (Nat.zero_lt_of_lt high) rows n 0
  let s := toBatch high layout body
  let run := s.execute f.nextEnv f.reserve q.nextAddress
  let down := run.smaller.elim (fun same => same ▸ f.down) (fun edge => edge.trans f.down)
  exact ⟨⟨run.world,q.table,.retain q.history,Δ,⟨g,after⟩,run.exitEnv,g,Nat.le_refl _,q.nextAddress+n⟩,
    down,Nat.le_trans f.beyond (Nat.le_of_eq run.active.symm),fun _ hit => hit⟩

theorem funded (routing : Item1IntrinsicExpose.Routing) (q : State src V)
    (chain : Chain q.world H q.world.active q.fuel) (high : V < H)
    (rows : ∀ {a}, Var q.context a → row a < H) (room : g+1 ≤ q.fuel)
    (layout : Layout I V g n spec q.context Δ) (body : Bodies V spec)
    (after : Code I V Δ g) (heap : EnvFunded H q.env) :
    let out := (step routing q chain high rows room layout body after).out
    Nonempty (Chain out.world H out.world.active out.fuel) ∧ EnvFunded H out.env := by
  let f := Item1IntrinsicFuelAllocation.fork routing q.env q.history (chain.take room) (Nat.zero_lt_of_lt high) rows n 0
  let run := (toBatch high layout body).execute f.nextEnv f.reserve q.nextAddress
  exact ⟨⟨run.fuel⟩,Item1IntrinsicFundedBatch.paid run.trace (Item1IntrinsicFundedAllocation.forkEnv f heap)⟩

end Item1IntrinsicSevenBatch
