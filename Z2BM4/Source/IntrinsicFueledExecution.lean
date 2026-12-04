import Z2BM4.Source.IntrinsicFuelUnpack
import Z2BM4.Source.IntrinsicFueledDispatch

namespace Item1IntrinsicFueledExecution

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var)

open Item1IntrinsicDescriptor (Code row)

open Item1IntrinsicDescriptorHeap (NameSource)

open Item1IntrinsicStoredTransfers (State)

open Item1IntrinsicFueledDispatch (Source prepareOne dispatch)

open Item1IntrinsicStoredFuel (EnvFunded)

open Item1IntrinsicFuelAllocation (Chain)

open Item1IntrinsicStoredAllocation (sourceWidth)

variable {I : Structure sig} {src : NameSource I} {V H : Nat}

structure Placed (H : Nat) (q : State src V) where
  chain : Chain q.world H q.world.active q.fuel
  heap : EnvFunded H q.env

theorem Placed.rows {q : State src V} (v : Placed H q) {a} (x : Var q.context a) : row a < H :=
  (v.heap x).fits

/-- In each allocating case the newly stored grade and the active grade are
funded at two endpoints of the same output matrix. -/
noncomputable def preserve (routing : Item1IntrinsicExpose.Routing) (q : State src V)
    (v : Placed H q) (high : V < H) {d} (code : Code I V q.context d)
    (issued : q.pc = ⟨d,code⟩) (source : Source code) :
    Placed H (dispatch routing q v.chain high v.rows code issued source).out := by
  have fit := Item1IntrinsicFueledDispatch.paid issued
  cases code with
  | first | next => exact nomatch source
  | call _ f p xs =>
    have live := Item1IntrinsicStoredFuel.call routing q f p xs v.heap
    exact ⟨Classical.choice live.1,live.2⟩
  | unpack cap n m t k =>
    have live := Item1IntrinsicFuelUnpack.openToken_funded routing q cap m t k v.heap
    exact ⟨Classical.choice live.2,live.1⟩
  | alloc bound cap kind refs body next =>
    let f := prepareOne routing q v.chain high v.rows (by omega) 0
    have low := Nat.lt_of_le_of_lt cap high
    exact ⟨(f.reserve.paid low q.nextAddress (e := 0) (Nat.zero_le _) (Nat.le_refl _)).2,
      Item1IntrinsicFundedAllocation.ordinary f.reserve low kind refs body q.nextAddress
        (by omega) (Item1IntrinsicFundedAllocation.forkEnv f v.heap)⟩
  | allocBatch grade spec layout body after =>
    have h := Item1IntrinsicSevenBatch.funded routing q v.chain high v.rows (by omega) layout body after v.heap
    exact ⟨Classical.choice h.1,h.2⟩
  | pack cap n m a next =>
    let f := prepareOne routing q v.chain high v.rows (by omega) 0
    have low : 0<H := by omega
    exact ⟨(f.reserve.paid low q.nextAddress (e := 0) (Nat.zero_le _) (Nat.le_refl _)).2,
      Item1IntrinsicFundedAllocation.pack f.reserve n m a low q.nextAddress
        (Item1IntrinsicFundedAllocation.forkEnv f v.heap)⟩
  | fresh r D cap next =>
    let f := prepareOne routing q v.chain high v.rows (by omega) (sourceWidth q.history source.val.assignment [])
    have low := Nat.lt_of_le_of_lt cap high
    exact ⟨(f.reserve.paid low q.nextAddress (e := 0) (Nat.zero_le _) (Nat.le_refl _)).2,
      Item1IntrinsicFundedAllocation.fresh f.reserve low
        (Item1IntrinsicFueledDispatch.sourceAt q source.val source.property f) q.nextAddress
        (Item1IntrinsicFundedAllocation.forkEnv f v.heap)⟩

structure Entry (src : NameSource I) (V H : Nat) where
  state : State src V
  placed : Placed H state

/-- Physical fuel and storage for the empty initial heap. The height of
this single seed is independent of the requested initial fuel. -/
def start (src : NameSource I) (V d : Nat) (code : Code I V [] d) : Entry src V (V+1) :=
  let w := Item1IntrinsicFueledDispatch.initialWorld (V+1) d
  let st : State src V := ⟨w,_,.empty, List.nil,⟨d,code⟩,
    fun ⟨i,h⟩ => by cases i <;> contradiction,d,Nat.le_refl _,0⟩
  ⟨st,Item1IntrinsicFueledDispatch.initialChain (V+1) d,fun ⟨i,h⟩ => by cases i <;> contradiction⟩

theorem startBelow (src : NameSource I) (V d : Nat) (code : Code I V [] d) :
    GeneratedStrictDescent (start src V d code).state.world.matrix (Item1Reduction.Oracle.seedMatrix (V+3)) :=
  Item1IntrinsicFueledDispatch.initialBelow (V+1) d

end Item1IntrinsicFueledExecution
