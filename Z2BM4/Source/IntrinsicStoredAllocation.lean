import Z2BM4.Source.IntrinsicAllocation
import Z2BM4.Source.IntrinsicStoredValue

namespace Item1IntrinsicStoredAllocation

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var Vars)

open Item1IntrinsicDescriptor (Tag row Code signature Param args Ordinary)

open Item1IntrinsicDescriptorHeap (NameSource Token)

open Item1IntrinsicDeclarationHistory (Recipe Directory Declares Prefix)

open Item1IntrinsicGeometry (World)

open Item1IntrinsicAllocation (Site)

open Item1IntrinsicStoredValue (Value Valid Shape)

open Item1IntrinsicMarkerParameters (Earlier)

open Item1IntrinsicQuantified (N Ty)

variable {I : Structure sig} {V : Nat} {source : NameSource I} {table : Directory I} {w : World} {Γ : List (Tag I)}

structure Ready (env : Item1IntrinsicStoredValue.Env (V := V) source table w w.active Γ) (r : Nat) where
  site : Site w r
  vacant : table site.binder = none
  held : ∀ {a} (x : Var Γ a), isAncestor w.matrix.val.raw (row a) (env x).value.col site.binder = true

/-- The logical birth address exceeds every label in the retained capture
prefix. The heap uses this new address for the freshly allocated record. -/
def nextAddress (w : World) : Nat → Nat
  | 0 => 0
  | i+1 => max (nextAddress w i) (w.labels i+1)

structure Installed (V : Nat) (source : NameSource I) (table : Directory I) (old : World)
    (Γ : List (Tag I)) (t : Tag I) where
  world : World
  down : GeneratedStrictDescent world.matrix old.matrix
  env : Item1IntrinsicStoredValue.Env (V := V) source table world world.active (t::Γ)

private theorem keep {r a} {v : Value I V a} (h : Valid source table w v)
    (site : Site w r) (before : v.col < site.binder) (addr : Nat) {newTable : Directory I}
    (decls : ∀ {i f}, Declares table i f → Declares newTable i f) :
    Valid source newTable (site.install addr) v := by
  induction h with
  | @record t col address caps kids grade body funded lab sh links children ih =>
    change col < site.binder at before
    have inside := Nat.lt_trans before (isAncestor_lt site.reserved)
    apply Valid.record ((site.installLabel addr (Nat.ne_of_lt before)).trans lab) _
      (fun x => (site.installEdges addr (Nat.le_of_lt inside) _).trans (links x))
      (fun x => ih x (Nat.lt_trans (isAncestor_lt (links x)) before))
    cases t with
    | marker => exact ⟨sh.1,decls sh.2⟩
    | base t => obtain ⟨_,a⟩ := t; cases a <;> exact sh

/-- Actual BM4 resize, new record and assignment. Entering a saved body reads
the same code and grade that the allocating instruction supplied. -/
private def install (env : Item1IntrinsicStoredValue.Env (V := V) source table w w.active Γ)
    {t : Tag I} {caps : List (Tag I)} (ready : Ready env (row t)) (refs : Vars Γ caps)
    (grade : Nat) (body : (p : Param t) → (signature I V).Label (args t p ++ caps))
    (funded : ∀ p, (body p).1 ≤ grade) (addr : Nat) {table' : Directory I}
    (decls : ∀ {j f}, Declares table j f → Declares table' j f) (sh : Shape source table' t ready.site.binder caps) :
    Installed V source table' w Γ t := by
  let site := ready.site
  let kids : ∀ {a}, Var caps a → Value I V a := fun x => (env (refs.get x)).value
  let recd := Value.record (t := t) site.binder addr caps kids grade body funded
  have saved : Valid source table' (site.install addr) recd := by
    apply Valid.record (site.installReserved addr) sh
      (fun x => (site.installEdges addr (Nat.le_of_lt (isAncestor_lt site.reserved)) _).trans (ready.held (refs.get x)))
      (fun x => keep (env (refs.get x)).valid site (isAncestor_lt (ready.held (refs.get x))) addr decls)
  refine ⟨site.install addr,.single (site.step addr),?_⟩
  rintro a ⟨i,h⟩
  cases i with
  | zero =>
    cases h
    exact ⟨recd,saved,(site.installEdges addr (Nat.le_refl _) _).trans site.reserved⟩
  | succ i =>
    let x : Var Γ a := ⟨i,h⟩
    exact ⟨(env x).value,keep (env x).valid site (isAncestor_lt (ready.held x)) addr decls,
      (site.installEdges addr (Nat.le_refl _) _).trans (env x).edge⟩

def ordinary (env : Item1IntrinsicStoredValue.Env (V := V) source table w w.active Γ)
    {t : Tag I} {caps} {e : Nat} (kind : Ordinary t) (refs : Vars Γ caps)
    (body : (p : Param t) → Code I V (args t p ++ caps) e) (ready : Ready env (row t))
    (address : Nat := nextAddress w ready.site.binder) :
    Installed V source table w Γ t :=
  install env ready refs e (fun p => ⟨e,body p⟩) (fun _ => Nat.le_refl _) address (fun d => d)
    (by cases t with | marker => exact False.elim kind | base a => obtain ⟨_,t⟩ := a; cases t <;> first | trivial | exact False.elim kind)

def pack (env : Item1IntrinsicStoredValue.Env (V := V) source table w w.active Γ)
    {Y r D} (n : I.Carrier N) (m : Var Γ (.marker Y r D)) (v : Var Γ (.base ⟨r,D n⟩)) (ready : Ready env 0)
    (address : Nat := nextAddress w ready.site.binder) :
    Installed V source table w Γ (Token n Y) :=
  install env (t := Token n Y) ready (.cons m (.cons v .nil)) 0 (fun p => nomatch p)
    (fun p => nomatch p) address (fun d => d) (Or.inr ⟨⟨r,D⟩,rfl⟩)

/-- An oracle receipt is a fresh row-zero record for an external set.
It has neither private fields nor a callable body. -/
def receipt (env : Item1IntrinsicStoredValue.Env (V := V) source table w w.active Γ)
    {Y} (authorized : Item1IntrinsicTokenOrigin.External source Y) (y : I.Carrier N)
    (ready : Ready env 0) (address : Nat) :
    Installed V source table w Γ (Token y Y) :=
  install env (t := Token y Y) ready .nil 0 (fun p => nomatch p) (fun p => nomatch p)
    address (fun h => h) (Or.inl authorized)

structure SourceAt (source : NameSource I) (table : Directory I) (i r : Nat) (D : I.Carrier N → Ty I r) where
  recipe : Recipe I
  family : recipe.family = ⟨r,D⟩
  vacant : table i = none
  earlier : Earlier source recipe.assignment i

def fresh (env : Item1IntrinsicStoredValue.Env (V := V) source table w w.active Γ)
    {r D} (ready : Ready env (r+2)) (info : SourceAt source table ready.site.binder r D)
    (address : Nat := nextAddress w ready.site.binder) :
    Installed V source (table.install ready.site.binder info.recipe) w Γ
      (.marker (source.name (ready.site.binder+1)) r D) :=
  install env (t := .marker (source.name (ready.site.binder+1)) r D) ready .nil 0
    (fun p => nomatch p) (fun p => nomatch p) address (Directory.oldInstall info.vacant)
    ⟨rfl,⟨info.recipe,if_pos rfl,info.family⟩⟩

def SourceAt.extend {i r D} (info : SourceAt source table i r D) (prev : Prefix source table) :
    Prefix source (table.install i info.recipe) :=
  prev.fresh i info.recipe info.vacant info.earlier

/-- A name contributes precisely its index in the supply, or zero if external. -/
noncomputable def nameWidth (src : NameSource I) (X : I.Carrier Item1IntrinsicQuantified.S) : Nat := by
  classical
  exact if found : ∃ i, X = src.name i then found.choose else 0

theorem nameWidth_at (src : NameSource I) (i : Nat) : nameWidth src (src.name i) = i := by
  classical
  have found : ∃ j, src.name i = src.name j := ⟨i,rfl⟩
  exact (dif_pos found).trans (src.injective found.choose_spec).symm

noncomputable def namesWidth (src : NameSource I) : List (I.Carrier Item1IntrinsicQuantified.S) → Nat
  | [] => 0
  | X :: xs => max (nameWidth src X) (namesWidth src xs)

theorem namesWidth_le_iff {src : NameSource I} {names : List (I.Carrier Item1IntrinsicQuantified.S)} {b : Nat} :
    namesWidth src names ≤ b ↔ ∀ X ∈ names, nameWidth src X ≤ b := by
  induction names with
  | nil => simp [namesWidth]
  | cons X xs tail => simp [namesWidth,Nat.max_le,tail]

/-- A width fixed by the current directory and the actual parameter names. -/
noncomputable def sourceWidth {F} (trace : Prefix source table) (η : YesMetaZFC.Logic.FirstOrder.Env I [] F)
    (reserved : List (I.Carrier Item1IntrinsicQuantified.S)) : Nat :=
  max trace.limit (namesWidth source (Item1IntrinsicMarkerParameters.parameters η ++ reserved)) + 1

theorem sourceWidth_earlier {F} (trace : Prefix source table) (η : YesMetaZFC.Logic.FirstOrder.Env I [] F)
    (reserved : List (I.Carrier Item1IntrinsicQuantified.S)) {i} (enough : sourceWidth trace η reserved ≤ i) :
    Earlier source η i := by
  intro x j eq
  let names := Item1IntrinsicMarkerParameters.parameters η ++ reserved
  have contains : η.freeVal x ∈ names :=
    List.mem_append_left _ (Item1IntrinsicMarkerParameters.parameter_mem F η.freeVal x)
  have bound := (namesWidth_le_iff.mp (Nat.le_refl (namesWidth source names))) _ contains
  rw [eq,nameWidth_at] at bound
  change max trace.limit (namesWidth source names) + 1 ≤ i at enough
  omega

end Item1IntrinsicStoredAllocation
