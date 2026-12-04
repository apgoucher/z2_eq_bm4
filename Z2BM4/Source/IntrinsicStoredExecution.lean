import Z2BM4.Source.IntrinsicStoredAllocation
import Z2BM4.Source.IntrinsicStoredTransfers

namespace Item1IntrinsicStoredExecution

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicDescriptor (Code row)

open Item1IntrinsicDescriptorHeap (NameSource)

open Item1IntrinsicStoredAllocation (Ready SourceAt)

open Item1IntrinsicStoredTransfers (State Step)

variable {I : Structure sig} {src : NameSource I} {V : Nat}

def Resources (q : State src V) : {d : Nat} → Code I V q.context d → Type
  | _, .first .. | _, .next .. | _, .allocBatch .. => Empty
  | _, .call .. | _, .unpack .. => Unit
  | _, .alloc (t := t) .. => Ready q.env (row t)
  | _, .pack .. => Ready q.env 0
  | _, .fresh r D _ _ => (site : Ready q.env (r+2)) × SourceAt src q.table site.site.binder r D

noncomputable def dispatch (routing : Item1IntrinsicExpose.Routing) (q : State src V) {d}
    (code : Code I V q.context d) (issued : q.pc = ⟨d,code⟩) (ready : Resources q code) : Step q := by
  have paid := q.funded
  rw [issued] at paid
  change d ≤ q.fuel at paid
  cases code with
  | first | next | allocBatch => exact nomatch ready
  | call _ f p xs => exact Item1IntrinsicStoredTransfers.call routing q f p xs
  | unpack fits n m t k => exact Item1IntrinsicStoredTransfers.openToken routing q fits m t k
  | alloc grade fits kind refs body next =>
    let a := Item1IntrinsicStoredAllocation.ordinary q.env kind refs body ready q.nextAddress
    exact ⟨⟨a.world,q.table,.retain q.history,_,⟨_,next⟩,a.env,q.fuel-1,
      Nat.le_sub_one_of_lt paid,q.nextAddress+1⟩,a.down,Nat.le_refl _,fun _ old => old⟩
  | pack fits n m v next =>
    let a := Item1IntrinsicStoredAllocation.pack q.env n m v ready q.nextAddress
    exact ⟨⟨a.world,q.table,.retain q.history,_,⟨_,next⟩,a.env,q.fuel-1,
      Nat.le_sub_one_of_lt paid,q.nextAddress+1⟩,a.down,Nat.le_refl _,fun _ old => old⟩
  | fresh r D _ next =>
    let site := ready.1
    let s := ready.2
    let a := Item1IntrinsicStoredAllocation.fresh q.env site s q.nextAddress
    refine ⟨⟨a.world,_,s.extend q.history,_,⟨_,next (src.name (site.site.binder+1))⟩,a.env,q.fuel-1,
      Nat.le_sub_one_of_lt paid,q.nextAddress+1⟩,a.down,Nat.le_refl _,?_⟩
    intro i recipe _ live
    have ne : i ≠ site.site.binder := fun same => by cases same; rw [s.vacant] at live; contradiction
    exact (if_neg ne).trans live

end Item1IntrinsicStoredExecution
