import Z2BM4.Source.IntrinsicBatchSource
import Z2BM4.Source.IntrinsicFueledExecution
import Z2BM4.Source.IntrinsicSourceTransfer

namespace Item1IntrinsicLinkedInternal

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var)

open Item1IntrinsicDescriptor (Code)

open Item1IntrinsicDescriptorHeap (NameSource)

open Item1IntrinsicSourceTree (SourcedWith SourcedValueWith EnvSourcedWith Permits Permission)

open Item1IntrinsicFuelAllocation (Fork)

open Item1IntrinsicFueledExecution (Entry)

open Item1IntrinsicFueledDispatch (prepareOne dispatch Source)

open Item1IntrinsicStoredTransfers (State)

open Item1IntrinsicQuantified (N S)

open Item1IntrinsicTokenOrigin (External)

variable {I : Structure sig} {src : NameSource I} {V H : Nat}

private theorem atFork {q : State src V} {d n floor} {ok : Permission I}
    (f : Fork q.env H d n floor) (old : EnvSourcedWith ok q.env) : EnvSourcedWith ok f.nextEnv := by
  intro a x
  rw [f.values x]
  exact old x

private theorem extend {ok : Permission I} {table w Γ t}
    (env : Item1IntrinsicStoredValue.Env (V := V) src table w w.active (t::Γ))
    (head : SourcedValueWith ok (env Var.newest).value)
    (tail : ∀ {a} (x : Var Γ a), SourcedValueWith ok (env x.weaken).value) : EnvSourcedWith ok env := by
  rintro a ⟨(_|i),h⟩
  · cases h; exact head
  · exact tail ⟨i,h⟩

theorem preserve (routing : Item1IntrinsicExpose.Routing) (wide : V < H) (P : I.Carrier S)
    (externalName : External src P) (R : I.Carrier N → I.Carrier N → Prop)
    (entry : Entry src V H) {d} (c : Code I V entry.state.context d)
    (issued : entry.state.pc = ⟨d,c⟩) (s : Source c) (known : SourcedWith (Permits P R) c)
    (heap : EnvSourcedWith (Permits P R) entry.state.env) :
    let out := (dispatch routing entry.state entry.placed.chain wide entry.placed.rows c issued s).out
    SourcedWith (Permits P R) out.pc.2 ∧ EnvSourcedWith (Permits P R) out.env := by
  let q := entry.state
  have enough := Item1IntrinsicFueledDispatch.paid issued
  cases c with
  | first | next => exact nomatch s
  | call _ f p xs => exact Item1IntrinsicSourceTransfer.callWith routing q f p xs heap
  | unpack cap n m t k => exact Item1IntrinsicSourceTransfer.unpackWith routing q cap m t k P externalName R heap
  | alloc grade cap kind refs body next =>
    let f := prepareOne routing q entry.placed.chain wide entry.placed.rows (by dsimp [q]; omega) 0
    have held : EnvSourcedWith (Permits P R) f.nextEnv := atFork f heap
    refine ⟨known.2,extend _ (.record known.1 (fun x => held (refs.get x))) (fun x => held x)⟩
  | allocBatch grade spec layout body after =>
    exact Item1IntrinsicBatchSource.preserves _ routing q entry.placed.chain wide entry.placed.rows
      (by dsimp [q]; omega) layout body after known.1 known.2 heap
  | pack cap n m v next =>
    let f := prepareOne routing q entry.placed.chain wide entry.placed.rows (by dsimp [q]; omega) 0
    have held : EnvSourcedWith (Permits P R) f.nextEnv := atFork f heap
    refine ⟨known,?_⟩
    apply extend
    · apply SourcedValueWith.record
      · intro p; exact (show Empty from p).elim
      · rintro a ⟨(_|(_|i)),hit⟩
        · cases hit; exact held m
        · cases hit; exact held v
        · exact nomatch hit
    · exact fun x => held x
  | fresh r D cap next =>
    let f := prepareOne routing q entry.placed.chain wide entry.placed.rows (by dsimp [q]; omega)
      (Item1IntrinsicStoredAllocation.sourceWidth q.history s.val.assignment [])
    have held : EnvSourcedWith (Permits P R) f.nextEnv := atFork f heap
    refine ⟨known.2 _,?_⟩
    apply extend
    · apply SourcedValueWith.record
      · intro p; exact (show Empty from p).elim
      · rintro a ⟨i,hit⟩; cases i <;> contradiction
    · exact fun x => held x

end Item1IntrinsicLinkedInternal
