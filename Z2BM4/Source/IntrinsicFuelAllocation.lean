import Z2BM4.Source.IntrinsicCallReserve
import Z2BM4.Source.IntrinsicRepresentatives
import Z2BM4.Source.IntrinsicStoredAllocation

namespace Item1IntrinsicFuelAllocation

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicGeometry (World)

open Item1IntrinsicCode (Var Vars)

open Item1IntrinsicDescriptor (Tag row Code Param args Ordinary)

open Item1IntrinsicDescriptorHeap (NameSource)

open Item1IntrinsicDeclarationHistory (Directory Prefix)

open Item1IntrinsicStoredAllocation (Ready)

open Item1IntrinsicStoredValue (Env)

open Item1IntrinsicAllocation (Site)

/-- The distinguished endpoint is the last position of the chain. -/
structure Chain (w : World) (H tip d : Nat) where
  mark : Fin d → Nat
  ordered : ∀ i j, i<j → isAncestor w.matrix.val.raw H (mark i) (mark j) = true
  endEdge : ∀ i, isAncestor w.matrix.val.raw H (mark i) tip = true

variable {w w' : World} {H tip d : Nat}

def Chain.take (c : Chain w H tip d) {e} (le : e ≤ d) : Chain w H tip e :=
  ⟨fun i => c.mark (i.castLE le), fun i j lt => c.ordered (i.castLE le) (j.castLE le) lt, fun i => c.endEdge (i.castLE le)⟩

/-- The callee's fuel ancestors are saved at its own binder. A call
restores all those edges at its new active column, regardless of callee row. -/
def Chain.transfer (c : Chain w H tip d) {dest} (inside : tip < w.active)
    (keep : ∀ {i j}, j < w.active → isAncestor w.matrix.val.raw H i j = true →
      isAncestor w'.matrix.val.raw H i j = true)
    (saved : ∀ {i}, isAncestor w.matrix.val.raw H i tip = true →
      isAncestor w'.matrix.val.raw H i dest = true) : Chain w' H dest d :=
  ⟨c.mark, fun i j lt => keep (Nat.lt_trans (isAncestor_lt (c.endEdge j)) inside) (c.ordered i j lt),
    fun i => saved (c.endEdge i)⟩

def Chain.resize (c : Chain w H tip d) {r} (site : Site w r) (addr : Nat) (inside : tip ≤ w.active) :
    Chain (site.install addr) H tip d :=
  ⟨c.mark,fun i j lt =>
    (site.installEdges addr (Nat.le_trans (Nat.le_of_lt (isAncestor_lt (c.endEdge j))) inside) H).trans (c.ordered i j lt),
    fun i => (site.installEdges addr inside H).trans (c.endEdge i)⟩

variable {I : Structure sig} {V : Nat} {src : NameSource I} {table : Directory I} {Γ : List (Tag I)}

structure Reserve (env : Item1IntrinsicStoredValue.Env (V := V) src table w w.active Γ) (H d n : Nat) where
  mark : Fin n → Nat
  vacant : ∀ i, table (mark i) = none
  active : ∀ i k, k < H → isAncestor w.matrix.val.raw k (mark i) w.active = true
  ordered : ∀ i j, i<j → ∀ k < H, isAncestor w.matrix.val.raw k (mark i) (mark j) = true
  held : ∀ i {a} (x : Var Γ a), isAncestor w.matrix.val.raw (row a) (env x).col (mark i) = true
  saved : ∀ i, Chain w H (mark i) d
  running : Chain w H w.active d
  room : w.active+n+1 ≤ w.matrix.val.raw.length

structure Fork (env : Item1IntrinsicStoredValue.Env (V := V) src table w w.active Γ) (H d n floor : Nat) where
  world : World
  down : GeneratedStrictDescent world.matrix w.matrix
  beyond : w.active ≤ world.active
  labels : ∀ i < w.active, world.labels i = w.labels i
  parents : ∀ i < w.active, ∀ k, parent k world.matrix.val.raw i = parent k w.matrix.val.raw i
  nextEnv : Item1IntrinsicStoredValue.Env (V := V) src table world world.active Γ
  values : ∀ {a} (x : Var Γ a), (nextEnv x).value = (env x).value
  reserve : Reserve nextEnv H d n
  lower : ∀ i, floor ≤ reserve.mark i
  newSlot : ∀ i, w.active ≤ reserve.mark i
  incomingSlot : ∀ j {k i}, k<H → isAncestor w.matrix.val.raw k i w.active = true →
    isAncestor world.matrix.val.raw k i (reserve.mark j) = true
  incomingRun : ∀ {k i}, k<H → isAncestor w.matrix.val.raw k i w.active = true →
    isAncestor world.matrix.val.raw k i world.active = true

/-- Fork one inherited chain at its last selected ancestor. The number of
binders and the lowest allowed physical column are chosen at execution,
without increasing the fuel row or either saved grade. -/
noncomputable def fork (routing : Item1IntrinsicExpose.Routing)
    (env : Item1IntrinsicStoredValue.Env (V := V) src table w w.active Γ)
    (trace : Prefix src table) (c : Chain w H w.active (d+1)) (positive : 0<H)
    (below : ∀ {a}, Var Γ a → row a < H) (n floor : Nat) : Fork env H d n floor := by
  let offset := max trace.limit floor
  let g := Item1IntrinsicCallReserve.fromEdge routing w (c.endEdge (Fin.last d)) n (offset+n)
  let idx (i : Fin n) : Fin (offset+n+1) := ⟨offset+i.val,by have := i.isLt; omega⟩
  have idxLast (i : Fin n) : idx i < Fin.last (offset+n) := by change offset+i.val < offset+n; have := i.isLt; omega
  have increases (j : Fin (offset+n+1)) : j.val ≤ g.mark j := by
    obtain ⟨j,hj⟩ := j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      let i : Fin (offset+n+1) := ⟨j,by omega⟩
      have step := isAncestor_lt (g.chain i ⟨j+1,hj⟩ (Nat.lt_succ_self j) 0 positive)
      exact Nat.le_trans (Nat.succ_le_succ (ih i.isLt)) step
  let atSlot (j : Fin (offset+n+1)) : Chain g.world H (g.mark j) d :=
    ⟨fun i => c.mark i.castSucc,
     fun i l lt => (Item1IntrinsicRepresentatives.preservedEdge g.parents
        (isAncestor_lt (c.endEdge l.castSucc))) (c.ordered i.castSucc l.castSucc lt),
     fun i => g.captured j (c.ordered i.castSucc (Fin.last d) i.isLt)⟩
  let nextEnv : Item1IntrinsicStoredValue.Env (V := V) src table g.world g.world.active Γ := fun x =>
    let v := env x
    ⟨v.value,v.valid.prefix (isAncestor_lt v.edge) (fun _ h => h) g.labels
      (Item1IntrinsicRepresentatives.preservedEdge g.parents),g.last ▸ g.incoming (Fin.last _) (below x) v.edge⟩
  have after (i : Fin n) : offset ≤ g.mark (idx i) := Nat.le_trans (Nat.le_add_right _ _) (increases (idx i))
  have room := g.room
  refine ⟨g.world,g.down,g.last ▸ g.beyond (Fin.last _),g.labels,g.parents,nextEnv,fun _ => rfl,
    ⟨fun i => g.mark (idx i),fun i => trace.vacant (Nat.le_trans (Nat.le_max_left _ _) (after i)),
     fun i k low => g.last ▸ g.chain (idx i) (Fin.last _) (idxLast i) k low,
     fun i j lt k low => g.chain (idx i) (idx j) (Nat.add_lt_add_left lt offset) k low,
     fun i {_} x => g.incoming (idx i) (below x) (env x).edge,
     fun i => atSlot (idx i),g.last ▸ atSlot (Fin.last _),by omega⟩,
    fun i => Nat.le_trans (Nat.le_max_right _ _) (after i),fun i => g.beyond (idx i),
    fun j {_ _} low prior => g.incoming (idx j) low prior,fun {_ _} low prior => g.last ▸ g.incoming (Fin.last _) low prior⟩

section Consume

variable {env : Item1IntrinsicStoredValue.Env (V := V) src table w w.active Γ} {n r : Nat}

def Reserve.head (b : Reserve env H d (n+1)) (low : r<H) : Ready env r :=
  ⟨⟨b.mark 0,b.active 0 r low,by have := b.room; omega⟩,b.vacant 0,b.held 0⟩

/-- Consume one physical binder, retaining access to every old variable and
the newly installed record at each remaining binder. The shorter fuel chains
at all these binders survive the resize. -/
def Reserve.tail (b : Reserve env H d (n+1)) {t : Tag I} (low : row t < H) (addr : Nat)
    {table' : Directory I}
    (next : Item1IntrinsicStoredValue.Env (V := V) src table' ((b.head low).site.install addr)
      w.active (t::Γ))
    (newSlot : (next Var.newest).col = b.mark 0)
    (oldSlot : ∀ {a} (x : Var Γ a), (next (x.weaken (B := t))).col = (env x).col)
    (same : ∀ j, j ≠ b.mark 0 → table' j = table j) : Reserve next H d n := by
  let site := (b.head low).site
  have limit (i : Fin n) := Nat.le_of_lt (isAncestor_lt (b.active i.succ (row t) low))
  have linked (i : Fin n) := b.ordered 0 i.succ (Nat.zero_lt_succ i.val) (row t) low
  refine ⟨fun i => b.mark i.succ,fun i => (same _ (Nat.ne_of_gt (isAncestor_lt (linked i)))).trans (b.vacant i.succ),
    fun i k hk => (site.installEdges addr (Nat.le_refl _) k).trans (b.active i.succ k hk),
    fun i j earlier k hk => (site.installEdges addr (limit j) k).trans (b.ordered i.succ j.succ (Nat.succ_lt_succ earlier) k hk),
    ?_,fun i => (b.saved i.succ).resize site addr (limit i),(b.running.resize site addr (Nat.le_refl _)),?_⟩
  · rintro i a ⟨(_|j),hit⟩
    · cases hit
      change isAncestor _ (row t) (next Var.newest).col _ = true
      rw [newSlot]
      exact (site.installEdges addr (limit i) (row t)).trans (linked i)
    · let x : Var Γ a := ⟨j,hit⟩
      change isAncestor _ (row a) (next x.weaken).col _ = true
      rw [oldSlot]
      exact (site.installEdges addr (limit i) (row a)).trans (b.held i.succ x)
  · change w.active+n+1 ≤ (zeroIterate 1 w.matrix.val).raw.length
    rw [length_zeroIterate]
    have := b.room
    omega

def Reserve.ordinary (b : Reserve env H d (n+1)) {t : Tag I} {caps : List (Tag I)} {e : Nat}
    (low : row t < H) (kind : Ordinary t) (refs : Vars Γ caps)
    (body : (p : Param t) → Code I V (args t p ++ caps) e) (addr : Nat) :
    let out := Item1IntrinsicStoredAllocation.ordinary env kind refs body (b.head low) addr
    Reserve out.env H d n :=
  b.tail low addr _ rfl (fun _ => rfl) (fun _ _ => rfl)

/-- The newborn closure and continuing command are in one matrix, each at
its separately requested fuel. No ancestry edge is lost when their requested
grades coincide. -/
def Reserve.paid (b : Reserve env H d (n+1)) {e g} (low : r < H) (addr : Nat)
    (saved : e ≤ d) (run : g ≤ d) :
    let site := (b.head low).site
    Chain (site.install addr) H site.binder e × Chain (site.install addr) H w.active g :=
  ⟨((b.saved 0).resize _ addr (Nat.le_of_lt (isAncestor_lt (b.active 0 r low)))).take saved,
   (b.running.resize _ addr (Nat.le_refl _)).take run⟩

end Consume

/-- A finite block of typed initializers. A later initializer may capture
any earlier member of this very block. Its saved grade is bounded by d,
independently of its index or the number of records. -/
inductive Batch (I : Structure sig) (V H d : Nat) :
    List (Tag I) → List (Tag I) → Nat → Type where
  | done {Γ : List (Tag I)} : Batch I V H d Γ Γ 0
  | alloc {Γ Δ : List (Tag I)} {t : Tag I} {caps : List (Tag I)} {n e : Nat} (kind : Ordinary t) (refs : Vars Γ caps)
      (body : (p : Param t) → Code I V (args t p ++ caps) e)
      (low : row t < H) (paid : e ≤ d) (tail : Batch I V H d (t::Γ) Δ n) :
      Batch I V H d Γ Δ (n+1)

/-- An execution trace identifies the stage, the actual reserved column,
the typed initializer and the address used by the evaluator at every step. -/
inductive BatchRun {src : NameSource I} {table : Directory I} (H d : Nat) :
    {Γ Δ : List (Tag I)} → {n : Nat} → Batch I V H d Γ Δ n →
    {w : World} → Item1IntrinsicStoredValue.Env (V := V) src table w w.active Γ →
    Nat → {w' : World} → Item1IntrinsicStoredValue.Env (V := V) src table w' w'.active Δ → Type where
  | done {Γ : List (Tag I)} {w : World} (env : Item1IntrinsicStoredValue.Env (V := V) src table w w.active Γ) (addr : Nat) :
      BatchRun H d .done env addr env
  | alloc {Γ Δ : List (Tag I)} {t : Tag I} {caps : List (Tag I)} {n e : Nat} {kind : Ordinary t} {refs : Vars Γ caps}
      {body : (p : Param t) → Code I V (args t p ++ caps) e} {low : row t < H} {paid : e ≤ d}
      {tail : Batch I V H d (t::Γ) Δ n} {w : World}
      {env : Item1IntrinsicStoredValue.Env (V := V) src table w w.active Γ}
      (b : Reserve env H d (n+1)) (addr : Nat) {out : World}
      {exit : Item1IntrinsicStoredValue.Env (V := V) src table out out.active Δ}
      (rest : BatchRun H d tail
        (Item1IntrinsicStoredAllocation.ordinary env kind refs body (b.head low) addr).env (addr+1) exit) :
      BatchRun H d (.alloc kind refs body low paid tail) env addr exit

structure BatchExit (env : Item1IntrinsicStoredValue.Env (V := V) src table w w.active Γ)
    {n Δ} (script : Batch I V H d Γ Δ n) (addr : Nat) (columns : Fin n → Nat) where
  world : World
  exitEnv : Item1IntrinsicStoredValue.Env (V := V) src table world world.active Δ
  trace : BatchRun H d script env addr exitEnv
  fuel : Chain world H world.active d
  smaller : world.matrix = w.matrix ∨ GeneratedStrictDescent world.matrix w.matrix
  active : world.active = w.active
  edges : ∀ {k i j}, j≤w.active → isAncestor w.matrix.val.raw k i j=true →
    isAncestor world.matrix.val.raw k i j=true
  /-- Every final slot is either the exact original value or has a fuel
  chain for its declared grade at its actual final physical column. -/
  slots : ∀ {a} (x : Var Δ a), (∃ y : Var Γ a, (exitEnv x).value = (env y).value) ∨
    Nonempty (Chain world H (exitEnv x).col (exitEnv x).value.grade)
  labels : ∀ j, (∀ i, j ≠ columns i) → world.labels j = w.labels j

noncomputable def Batch.execute {Δ n} (s : Batch I V H d Γ Δ n)
    (env : Item1IntrinsicStoredValue.Env (V := V) src table w w.active Γ)
    (b : Reserve env H d n) (addr : Nat) : BatchExit env s addr b.mark := by
  induction s generalizing w addr with
  | done =>
    exact ⟨w,env,.done env addr,b.running,Or.inl rfl,rfl,fun _ h => h,fun x => Or.inl ⟨x,rfl⟩,fun _ _ => rfl⟩
  | @alloc Γ Δ t caps n e kind refs body low paid _ ih =>
    let place := b.head low
    let installed := Item1IntrinsicStoredAllocation.ordinary env kind refs body place addr
    let rest := ih installed.env (b.ordinary low kind refs body addr) (addr+1)
    have desc : GeneratedStrictDescent rest.world.matrix w.matrix := by
      exact rest.smaller.elim (fun same => same ▸ installed.down) (fun step => step.trans installed.down)
    refine ⟨rest.world,rest.exitEnv,.alloc b addr rest.trace,rest.fuel,Or.inr desc,rest.active,
      fun before prior => rest.edges before ((place.site.installEdges addr before _).trans prior),?_,
      fun j other => (rest.labels j (fun i => other i.succ)).trans (place.site.installLabel addr (other 0))⟩
    intro a x
    rcases rest.slots x with ⟨⟨(_|i),hit⟩,eq⟩ | funded
    · right
      cases hit
      let v := installed.env Var.newest
      have same : (rest.exitEnv x).value = v.value := eq
      change Nonempty (Chain rest.world H (rest.exitEnv x).value.col (rest.exitEnv x).value.grade)
      rw [same]
      let chain : Chain installed.world H v.col v.value.grade := (b.paid low addr paid (Nat.le_refl d)).1
      have prior : v.col ≤ installed.world.active := Nat.le_of_lt (isAncestor_lt v.edge)
      exact ⟨⟨chain.mark,fun i j lt => rest.edges (Nat.le_trans (Nat.le_of_lt (isAncestor_lt (chain.endEdge j))) prior)
        (chain.ordered i j lt),fun i => rest.edges prior (chain.endEdge i)⟩⟩
    · exact Or.inl ⟨⟨i,hit⟩,eq⟩
    · exact Or.inr funded

end Item1IntrinsicFuelAllocation
