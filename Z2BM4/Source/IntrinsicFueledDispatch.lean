import Z2BM4.Source.IntrinsicSevenBatch
import Z2BM4.Source.IntrinsicStoredExecution
import Z2BM4.Source.OracleExecution

namespace Item1IntrinsicFueledDispatch

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicGeometry (World)

open Item1IntrinsicCode (Var)

open Item1IntrinsicDescriptor (Code row)

open Item1IntrinsicStoredTransfers (State Step)

open Item1IntrinsicStoredAllocation (SourceAt sourceWidth sourceWidth_earlier)

open Item1IntrinsicDeclarationHistory (Recipe)

open Item1IntrinsicFuelAllocation (Chain Fork fork)

open Item1IntrinsicDescriptorHeap (NameSource)

variable {I : Structure sig} {src : NameSource I} {V H : Nat}

/-- A single expansion of the seed initializes every finite local grade at
a fixed height. Positions 0 through d are all linked at the fuel row H. -/
def initialWorld (H d : Nat) : World :=
  ⟨Item1OracleExecution.allowance (H+1) d,fun _ => 0,d,by
    change d < ((validSeed ((H+1)+1)).expand (d+1)).raw.length
    rw [SeedExpansion.expand_l,SeedExpansion.length_l]; omega⟩

def initialChain (H d : Nat) : Chain (initialWorld H d) H (initialWorld H d).active d :=
  ⟨Fin.val,fun _i j lt => (Item1Reduction.Copy.seed_copy_levels (H+1) (d+1) lt
      (Nat.le_trans (Nat.le_of_lt j.isLt) (Nat.le_succ _))).2 (Nat.lt_succ_self _),
    fun i => (Item1Reduction.Copy.seed_copy_levels (H+1) (d+1) i.isLt (Nat.le_succ _)).2 (Nat.lt_succ_self _)⟩

theorem initialBelow (H d : Nat) :
    GeneratedStrictDescent (initialWorld H d).matrix (Item1Reduction.Oracle.seedMatrix (H+2)) :=
  .single (Item1OracleExecution.enter (H+1) d)

/-- The source of a descriptor is the only opcode-specific input supplied
by the compiler. All geometric resources are furnished by the evaluator. -/
def Source {Γ} : {d : Nat} → Code I V Γ d → Type
  | _, .first .. | _, .next .. => Empty
  | _, .fresh r D _ _ => {s : Recipe I // s.family = ⟨r,D⟩}
  | _, .call .. | _, .allocBatch .. | _, .alloc .. | _, .pack .. | _, .unpack .. => Unit

def prepared (q : State src V) {d n floor} (f : Fork q.env H d n floor) : State src V :=
  {q with world := f.world, env := f.nextEnv}

def finish (q : State src V) {d n floor} (f : Fork q.env H d n floor) (s : Step (prepared q f)) : Step q :=
  ⟨s.out,s.down.trans f.down,Nat.le_trans f.beyond s.active,
   fun before hit => s.retains (Nat.lt_of_lt_of_le before f.beyond) hit⟩

theorem paid {q : State src V} {d} {c : Code I V q.context d} (issued : q.pc = ⟨d,c⟩) : d ≤ q.fuel := by
  have h := q.funded; rw [issued] at h; exact h

noncomputable def prepareOne (routing : Item1IntrinsicExpose.Routing) (q : State src V)
    (c : Chain q.world H q.world.active q.fuel) (high : V < H)
    (rows : ∀ {a}, Var q.context a → row a < H) (positive : 0 < q.fuel) (floor : Nat) :
    Fork q.env H (q.fuel-1) 1 floor :=
  fork routing q.env q.history (c.take (by omega)) (by omega) rows 1 floor

def sourceAt (q : State src V) {r D} (s : Recipe I) (family : s.family = ⟨r,D⟩)
    (f : Fork q.env H (q.fuel-1) 1 (sourceWidth q.history s.assignment [])) :
    SourceAt src q.table (f.reserve.mark 0) r D :=
  ⟨s,family,f.reserve.vacant 0,sourceWidth_earlier q.history s.assignment [] (f.lower 0)⟩

/-- Fetch and execute in the inherited placement, with one extra internal
BM4 transfer at an allocating opcode to expose the saved fuel pivot. -/
noncomputable def dispatch (routing : Item1IntrinsicExpose.Routing) (q : State src V)
    (c : Chain q.world H q.world.active q.fuel) (high : V < H)
    (rows : ∀ {a}, Var q.context a → row a < H) {d} (code : Code I V q.context d)
    (issued : q.pc = ⟨d,code⟩) (source : Source code) : Step q := by
  have fits := paid issued
  cases code with
  | first | next => exact nomatch source
  | call _ f p xs => exact Item1IntrinsicStoredTransfers.call routing q f p xs
  | unpack cap _ m t k => exact Item1IntrinsicStoredTransfers.openToken routing q cap m t k
  | alloc bound cap kind refs body next =>
    let f := prepareOne routing q c high rows (by omega) 0
    exact finish q f (Item1IntrinsicStoredExecution.dispatch routing (prepared q f)
      (.alloc bound cap kind refs body next) issued (f.reserve.head (Nat.lt_of_le_of_lt cap high)))
  | allocBatch grade spec layout body after =>
    exact Item1IntrinsicSevenBatch.step routing q c high rows (by omega) layout body after
  | pack cap n m v next =>
    let f := prepareOne routing q c high rows (by omega) 0
    exact finish q f (Item1IntrinsicStoredExecution.dispatch routing (prepared q f)
      (.pack cap n m v next) issued (f.reserve.head (by omega)))
  | fresh r D cap next =>
    let s := source.val
    let f := prepareOne routing q c high rows (by omega) (sourceWidth q.history s.assignment [])
    exact finish q f (Item1IntrinsicStoredExecution.dispatch routing (prepared q f)
      (.fresh r D cap next) issued ⟨f.reserve.head (Nat.lt_of_le_of_lt cap high),sourceAt q s source.property f⟩)

end Item1IntrinsicFueledDispatch
