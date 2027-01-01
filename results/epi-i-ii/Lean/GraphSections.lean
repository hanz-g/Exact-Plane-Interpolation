import CentralChart
import TauCeti.AlgebraicGeometry.Scheme.SectionsBaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

/-! # Moving sections of the marked plane (I, Proposition 2.6)

Work over the split local coefficient ring. Construct the graphs of the
moving points and identify their scheme-theoretic central fibres and
their stalk ideals. The last theorem uses the central marked blow-up
identification and the exceptional classes. It does not assume graph
equations, tangent charts, the KS criterion or logarithmic vanishing.
-/

namespace EPI.Incidence.SurfaceTrace
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.Incidence.Coble.GeometricNef.Points
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open scoped AlgebraicGeometry Classical
universe u
variable {X : Scheme.{u}}
open EPI.Incidence.Coble.SectionCurve EPI.Incidence.Coble.GeometricNef
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open MonoidalCategory CategoryTheory.Limits
open MonoidalClosed EPI.Incidence.NormalDirections.Tangent
open TauCeti.SymmetricAlgebra AlgebraicGeometry.Proj
open EPI.Incidence.NormalDirections.Nested
open TauCeti.AlgebraicGeometry.BlowupTower
open EPI.Incidence.NormalDirections EPI.Incidence.PlaneMotion
variable {Y : Scheme.{u}}
open EPI.ExtRow
open EPI.ExtRow.Thickening EPI.Incidence.Coble.NormalPencil
open IsLocalRing EPI.ActualNormalConnecting.Realized
open LineExtension
attribute [-instance] TrivSqZeroExt.algebra' TrivSqZeroExt.module
open Module
open scoped Matrix
open Scheme.IdealSheafData Opposite

section
variable {k A S B : CommRingCat.{u}} (c : k ⟶ A) (j : k ⟶ S)
  (g : A ⟶ B) (p : S ⟶ B)
  (sq : IsPushout c j g p)
  (t : Fin 2 → A)
  (gen : ∀ (D : CommRingCat.{u}) (v w : A ⟶ D), c ≫ v = c ≫ w →
    (∀ i, v (t i) = w (t i)) → v = w)

include sq gen in
/-- For a plane chart over the base, the ideal of a section is generated
by the differences between its two coordinates and their values. -/
theorem section_kernel (d : B ⟶ S) (hd : p ≫ d = 𝟙 S) :
    RingHom.ker d.hom =
      Ideal.span {g (t 0) - p (d (g (t 0))), g (t 1) - p (d (g (t 1)))} := by
  let r := fun i => g (t i) - p (d (g (t i)))
  let I : Ideal B := Ideal.span {r 0,r 1}
  let D := CommRingCat.of (B ⧸ I)
  let f : B ⟶ D := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have a : p ≫ f = p ≫ d ≫ p ≫ f := by rw [← Category.assoc,hd,Category.id_comp]
  have b : f = d ≫ p ≫ f := by
    refine sq.hom_ext (gen D _ _ ?_ ?_) a
    · simp only [← Category.assoc c g,sq.w,Category.assoc j p,← a]
    · intro i
      change Ideal.Quotient.mk I (g (t i)) = Ideal.Quotient.mk I (p (d (g (t i))))
      apply Ideal.Quotient.eq.mpr
      change r i ∈ I
      exact Ideal.subset_span (show r i ∈ ({r 0,r 1} : Set B) from by fin_cases i <;> simp)
  apply le_antisymm
  · intro z hz
    change d z = 0 at hz
    change z ∈ I
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change f z = 0
    conv => lhs; rw [b]
    rw [CommRingCat.comp_apply,hz,map_zero]
  · apply Ideal.span_le.mpr
    have h (i) : r i ∈ RingHom.ker d.hom := by
      have x (s : S) : d (p s) = s := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hd) s
      change d (_ - _) = 0
      rw [map_sub,x,sub_self]
    exact Set.insert_subset (h 0) (Set.singleton_subset_iff.mpr (h 1))
end

section
variable {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V]
    (B : Basis (Fin 3) K V)

local notation "ℙ" => Proj (homogeneousSubmodule K V)

def plane_ring : CommRingCat.of K ⟶ Γ(ℙ,chart B 0) :=
  ((ℙ).baseRingToStructurePresheaf K).app (op (chart B 0))

def offset (q : Fin 3 → K) (k : Fin 2) : Γ(ℙ,chart B 0) :=
  ratio B 0 k.succ le_rfl - plane_ring B (q k.succ)

theorem plane_ring_ext (q : Fin 3 → K) (D : CommRingCat.{u})
    (v w : Γ(ℙ,chart B 0) ⟶ D) (e : plane_ring B ≫ v = plane_ring B ≫ w)
    (f : ∀ k, v (offset B q k) = w (offset B q k)) : v = w := by
  let _ := (plane_ring B).hom.toAlgebra
  let A := B.mvPolynomialEquivBasicOpen 0
  have c (a : K) : v (plane_ring B a) = w (plane_ring B a) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) a
  have t (k : Fin 2) : v (ratio B 0 k.succ le_rfl) = w (ratio B 0 k.succ le_rfl) := by
    have h := f k
    unfold offset at h
    rw [map_sub,map_sub,c] at h
    exact sub_left_inj.mp h
  have a : v.hom.comp A.toRingHom = w.hom.comp A.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have eq : A (MvPolynomial.C r) = plane_ring B r := A.commutes r
      exact (congrArg v eq).trans ((c r).trans (congrArg w eq).symm)
    · intro j
      let k := j.val.pred j.property
      have eq : A (MvPolynomial.X j) = ratio B 0 k.succ le_rfl := by
        rw [show k.succ = j.val from Fin.succ_pred j.val j.property]
        exact (B.mvPolynomialEquivBasicOpen_X 0 j).trans
          (ConcreteCategory.congr_hom ((ℙ).presheaf.map_id (op (chart B 0))) _).symm
      exact (congrArg v eq).trans ((t k).trans (congrArg w eq).symm)
  ext z
  obtain ⟨r,rfl⟩ := A.surjective z
  exact DFunLike.congr_fun a r
end

section
variable {K : Type u} [Field K] {Z S : Scheme.{u}}
    {s : Y ⟶ Z} {p : Z ⟶ S} {t : Spec (.of K) ⟶ S}
    {q : Y ⟶ Spec (.of K)} (b : IsPullback s q p t)
    (z : S ⟶ Z) [IsClosedImmersion z] (hz : z ≫ p = 𝟙 S)

include b hz in
/-- The central fibre of a closed graph is the reduced point picked
by the graph, including its scheme structure. -/
theorem graph_specializes (o : Spec (.of K)) :
    ∃ c : Y, IsClosed ({c} : Set Y) ∧ s c = z (t o) ∧
      z.ker.comap s = vanishingIdeal ⟨closure {c},isClosed_closure⟩ := by
  have a : (t ≫ z) ≫ p = 𝟙 _ ≫ t := by rw [Category.assoc,hz,Category.comp_id,Category.id_comp]
  let d := b.lift (t ≫ z) (𝟙 _) a
  have i : d ≫ s = t ≫ z := b.lift_fst _ _ _
  have j : d ≫ q = 𝟙 _ := b.lift_snd _ _ _
  have v : IsPullback d t s z := by
    refine IsPullback.of_right ?_ i b.flip
    rw [j,hz]
    exact IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩
  have : IsClosedImmersion d := MorphismProperty.of_isPullback v.flip inferInstance
  have e : Set.range d = {d o} := by
    ext y
    constructor
    · rintro ⟨a,rfl⟩
      rw [Subsingleton.elim a o]
      exact Set.mem_singleton _
    · rintro rfl
      exact ⟨o,rfl⟩
  refine ⟨d o,e ▸ d.isClosedEmbedding.isClosed_range,
    congrArg (fun f : Spec (.of K) ⟶ Z => f o) i,?_⟩
  rw [← ker_eq_comap_of_isPullback z v,d.ker_eq_vanishingIdeal_closure_range,e]
  rfl
end

section
variable {R : Type u} [CommRing R] (z : Spec (.of R) ⟶ X)
    (U : X.Opens) (h : ⊤ ≤ z ⁻¹ᵁ U)

/-- Evaluate a section on a graph contained in the given open. -/
def evaluateOn : Γ(X,U) ⟶ CommRingCat.of R :=
  z.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom

theorem evaluateOn_kernel [IsClosedImmersion z] (u : IsAffineOpen U) :
    z.ker.ideal ⟨U,u⟩ = RingHom.ker (evaluateOn z U h).hom := by
  let g := (Spec (.of R)).presheaf.map (homOfLE h).op ≫ (Scheme.ΓSpecIso (.of R)).hom
  have : IsIso (homOfLE h) := ⟨homOfLE le_top,Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  have : IsIso g := by dsimp only [g]; infer_instance
  rw [Scheme.Hom.ker_apply]
  ext a
  change z.app U a = 0 ↔ g (z.app U a) = 0
  exact ⟨fun e => by rw [e,map_zero],
    fun e => (ConcreteCategory.bijective_of_isIso g).injective (e.trans (map_zero g.hom).symm)⟩

variable [X.Over (Spec (.of R))] (hz : z ≫ X ↘ Spec (.of R) = 𝟙 _)

include hz in
theorem evaluateOn_base :
    (X.baseRingToStructurePresheaf R).app (op U) ≫ evaluateOn z U h = 𝟙 _ := by
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE,evaluateOn,Category.assoc,
    ← Category.assoc _ (z.appLE _ _ _)]
  erw [Scheme.Hom.appLE_comp_appLE z (X ↘ Spec (.of R)) ⊤ U ⊤ le_top h]
  have e (l : ⊤ ≤ (z ≫ X ↘ Spec (.of R)) ⁻¹ᵁ ⊤) :
      (z ≫ X ↘ Spec (.of R)).appLE ⊤ ⊤ l = 𝟙 _ := by
    revert l
    rw [hz]
    intro l
    exact (Scheme.Hom.appLE_eq_app (𝟙 (Spec (.of R))) (U:=⊤)).trans (by simp)
  rw [e,Category.id_comp,Iso.inv_hom_id]

theorem base_germ (x : X) (hx : x ∈ U) (a : R) :
    X.presheaf.germ U x hx ((X.baseRingToStructurePresheaf R).app (op U) a) =
      algebraMap R (X.presheaf.stalk x) a :=
  X.presheaf.germ_res_apply U.leTop x hx (baseRingToGlobalSections R X a)
end

section
variable {R K : Type u} [CommRing R] [Field K] [Algebra K R]
   {V : Type u} [AddCommGroup V] [Module K V]
   (B : Basis (Fin 3) K V) [X.Over (Spec (.of R))]
   (G : X ⟶ Proj (homogeneousSubmodule K V))
   (b : IsPullback G (X ↘ Spec (.of R))
     (Proj (homogeneousSubmodule K V) ↘ Spec (.of K))
     (Spec.map (CommRingCat.ofHom (algebraMap K R))))
   (z : Spec (.of R) ⟶ X) [IsClosedImmersion z]
   (hz : z ≫ X ↘ Spec (.of R) = 𝟙 _)
   (inU : ⊤ ≤ z ⁻¹ᵁ (G ⁻¹ᵁ chart B 0))
   (q : Fin 3 → K) (u : Fin 2 → R)
   (values : ∀ k, evaluateOn z _ inU (G.app (chart B 0) (offset B q k)) = u k)

include b hz values in
theorem graph_on_plane (x : X) (h : G x ∈ chart B 0) :
    z.ker.stalkIdeal x =
      let w := fun k : Fin 2 =>
        G.stalkMap x (ratioGerm B 0 k.succ (G x) h - algebraMap K _ (q k.succ)) -
          scalarGerm x (baseScalar (X ↘ Spec (.of R)) (u k))
      Ideal.span {w 0,w 1} := by
  let U := chart B 0
  let W := G ⁻¹ᵁ U
  have a := isAffineOpen_chart B 0
  have : IsAffineHom G := MorphismProperty.of_isPullback b.flip inferInstance
  let p := (X.baseRingToStructurePresheaf R).app (op W)
  let d := evaluateOn z W inU
  have sq : IsPushout (plane_ring B) (CommRingCat.ofHom (algebraMap K R)) (G.app U) p := by
    have r := isPushout_baseRingToStructurePresheaf_app_of_flat b
      a.isCompact a.isQuasiSeparated (W':=W) rfl
    rw [Scheme.Hom.app_eq_appLE G (U:=U)]
    exact r
  have e := section_kernel _ _ _ _ sq _ (plane_ring_ext B q) d (evaluateOn_base z W inU hz)
  let l := X.presheaf.germ W x h
  have t (k : Fin 2) :
      l.hom (G.app U (offset B q k) - p (d (G.app U (offset B q k)))) =
      G.stalkMap x (ratioGerm B 0 k.succ (G x) h - algebraMap K _ (q k.succ)) -
        scalarGerm x (baseScalar (X ↘ Spec (.of R)) (u k)) := by
    have v : d (G.app U (offset B q k)) = u k := values k
    rw [map_sub,v]
    refine congrArg₂ (fun s t : X.presheaf.stalk x => s - t) ?_ (base_germ W x h (u k))
    refine (G.germ_stalkMap_apply U x h _).symm.trans ?_
    apply congrArg (G.stalkMap x)
    unfold offset
    rw [map_sub]
    exact congrArg (fun s => ratioGerm B 0 k.succ (G x) h - s)
      (base_germ U (G x) h (q k.succ))
  have w := a.preimage G
  rw [z.ker.stalkIdeal_eq_map ⟨W,w⟩ x h,evaluateOn_kernel z W inU w,e,
    Ideal.map_span,Set.image_pair,t,t]
end

section
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
    [Algebra (ResidueField R) R] {Z : Scheme.{u}} [Z.Over (Spec (.of R))]
    {V : Type u} [AddCommGroup V] [Module (ResidueField R) V]
    (B : Basis (Fin 3) (ResidueField R) V) (G : Z ⟶ Proj (homogeneousSubmodule (ResidueField R) V))
    (b : IsPullback G (Z ↘ Spec (.of R))
      (Proj (homogeneousSubmodule (ResidueField R) V) ↘ Spec (.of (ResidueField R)))
      (Spec.map (CommRingCat.ofHom (algebraMap (ResidueField R) R))))
    (z : Spec (.of R) ⟶ Z) [IsClosedImmersion z]
    (hz : z ≫ Z ↘ Spec (.of R) = 𝟙 _)
    (inU : ⊤ ≤ z ⁻¹ᵁ (G ⁻¹ᵁ chart B 0))
    (q : Fin 3 → ResidueField R) (u : Fin 2 → maximalIdeal R)
    (values : ∀ k, evaluateOn z _ inU (G.app (chart B 0) (offset B q k)) = (u k : R))

include b hz values in
theorem graph_at_exceptional [X.Over (Spec (.of (ResidueField R)))] (j : X ⟶ Z)
    {π : X ⟶ Proj (homogeneousSubmodule (ResidueField R) V)} (e : j ≫ G = π)
    (x : X) (h : j x ∈ z.ker.support) :
    ∃ h : π x ∈ chart B 0,
      z.ker.stalkIdeal (j x) =
        graphIdeal (Z ↘ Spec (.of R)) j G e x
          (fun k : Fin 2 => ratioGerm B 0 k.succ _ h -
            algebraMap (ResidueField R) _ (q k.succ)) u := by
  subst π
  have d : G (j x) ∈ chart B 0 := by
    rw [← SetLike.mem_coe,Scheme.Hom.support_ker,closure_eq_iff_isClosed.mpr
      z.isClosedEmbedding.isClosed_range] at h
    obtain ⟨t,a⟩ := h
    rw [← a]
    exact inU (TopologicalSpace.Opens.mem_top t)
  exact ⟨d,graph_on_plane B G b z hz inU q (fun k => u k) values (j x) d⟩
end

section
variable {S D : Scheme.{u}} {G : X ⟶ Y} {p : X ⟶ S} {q : Y ⟶ D}
    {g : S ⟶ D} (b : IsPullback G p q g) (t : D ⟶ S) (a : t ≫ g = 𝟙 _)

def centralMap : Y ⟶ X :=
  b.lift (𝟙 Y) (q ≫ t)
    (by rw [Category.assoc,a,Category.comp_id,Category.id_comp])

theorem centralMap_left : centralMap b t a ≫ G = 𝟙 _ := b.lift_fst _ _ _

theorem centralMap_square : IsPullback (centralMap b t a) q p t := by
  refine IsPullback.of_right ?_ (b.lift_snd _ _ _) b
  rw [centralMap_left,a]
  exact IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩
end

section
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  [Algebra (ResidueField R) R]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  [X.Over (Spec (.of (ResidueField R)))] [IsAlgClosed (ResidueField R)]
  {V : Type u} [AddCommGroup V] [Module (ResidueField R) V] {n : ℕ}
  (T : BlowupTower (Proj (homogeneousSubmodule (ResidueField R) V)) n X)
  (tower : IsRegularPointTower _ T)
  [T.toBase.IsOver (Spec (.of (ResidueField R)))]
  {Z : Scheme.{u}} [Z.Over (Spec (.of R))]
  (G : Z ⟶ Proj (homogeneousSubmodule (ResidueField R) V))
  (pb : IsPullback G (Z ↘ Spec (.of R))
    (Proj (homogeneousSubmodule (ResidueField R) V) ↘ Spec (.of (ResidueField R)))
    (Spec.map (CommRingCat.ofHom (algebraMap (ResidueField R) R))))
  (base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) =
    Spec.map (CommRingCat.ofHom (algebraMap (ResidueField R) R)))
  (split : closedPoint R ≫ Spec.map (CommRingCat.ofHom (algebraMap (ResidueField R) R)) = 𝟙 _)
  (z : Fin n → (Spec (.of R) ⟶ Z)) [∀ i, IsClosedImmersion (z i)]
  (hz : ∀ i, z i ≫ Z ↘ Spec (.of R) = 𝟙 _)
  (o : Spec (.of (ResidueField R)))
  (dist : Function.Injective (fun i => z i (closedPoint R o)))
  {J : Z.IdealSheafData} (e : J = ∏ i, (z i).ker)
  {r : X ⟶ J.blowup}
  (sq : IsPullback r T.toBase J.blowupToBase (centralMap pb (closedPoint R) split))
  (E : Fin n → X.IdealSheafData)
  (fibre : ∀ i, (z i).ker.comap (r ≫ J.blowupToBase) = E i)
  (integral : ∀ i, IsIntegral (E i).subscheme)
  (smooth : ∀ i, SmoothOfRelativeDimension 1
    ((E i).subscheme ↘ Spec (.of (ResidueField R))))
  (cartier : ∀ i, (E i).IsEffectiveCartier)
  (classes : ∀ i, Coble.SectionCurve.divisor (cartier i) =
    totalClass (line (ResidueField R) V) T 0 (-Pi.single i 1))
  (B : Module.Basis (Fin 3) (ResidueField R) V)
  (q : Fin n → Fin 3 → ResidueField R)
  (norm : ∀ i, q i 0 = 1)
  (frame : Frame.Marking (ResidueField R) q)
  (u : Fin n → Fin 2 → maximalIdeal R)
  (inU : ∀ i, ⊤ ≤ (z i) ⁻¹ᵁ (G ⁻¹ᵁ chart B 0))
  (values : ∀ i k,
    evaluateOn (z i) _ (inU i) (G.app (chart B 0) (offset B (q i) k)) = (u i k : R))

include tower base hz dist e sq fibre integral smooth classes norm values in
/-- On a product plane the closed sections and their two affine coordinate
values suffice. No local equations of the graph ideals are supplied. -/
theorem closed_sections (par : SliceParameters frame.indices u) :
    IsPullback r (X ↘ Spec (.of (ResidueField R)))
      (J.blowupToBase ≫ Z ↘ Spec (.of R)) (closedPoint R) ∧
    TowerMarks (ResidueField R) r T ∧
    Nonempty (FullMarkedSlice T (J.blowupToBase ≫ Z ↘ Spec (.of R)) r) := by
  let s := centralMap pb (closedPoint R) split
  have b₀ := centralMap_square pb (closedPoint R) split
  have hg : (r ≫ J.blowupToBase) ≫ G = T.toBase := by
    rw [sq.w,Category.assoc,centralMap_left,Category.comp_id]
  choose c hc hsc hker using fun i => graph_specializes b₀ (z i) (hz i) o
  have inj : Function.Injective c := by
    intro i j w
    exact dist ((hsc i).symm.trans ((congrArg s w).trans (hsc j)))
  refine graph_family_distinct T tower _ G s (by rw [base]; exact pb.w) b₀
    (D:=fun i => (z i).ker) e sq hg E fibre integral smooth cartier classes B q norm
    frame c inj hc hker u ?_ par
  intro i y
  refine graph_at_exceptional B G pb (z i) (hz i) (inU i) (q i) (u i) (values i)
    (r ≫ J.blowupToBase) hg ((E i).subschemeι y) ?_
  have h : (E i).subschemeι y ∈ Set.range (E i).subschemeι := ⟨y,rfl⟩
  rw [range_subschemeι] at h
  have w : (E i).subschemeι y ∈ ((z i).ker.comap (r ≫ J.blowupToBase)).support := by
    rw [fibre]
    exact h
  rw [support_comap] at w
  exact w
end

section
variable {R K : Type u} [CommRing R] [Field K] [Algebra K R]
    {V : Type u} [AddCommGroup V] [Module K V] (B : Basis (Fin 3) K V)
    (q : Fin 3 → K) (u : Fin 2 → R)

local notation "ℙ" => Proj (homogeneousSubmodule K V)

/-- Evaluate on the moving point by substitution into the polynomial chart. -/
theorem motion_evaluation :
    ∃ e : Γ(ℙ,chart B 0) ⟶ CommRingCat.of R,
      plane_ring B ≫ e = CommRingCat.ofHom (algebraMap K R) ∧
      ∀ k, e (offset B q k) = u k := by
  let _ := (plane_ring B).hom.toAlgebra
  let A := B.mvPolynomialEquivBasicOpen 0
  let c (j : {j : Fin 3 // j ≠ 0}) :=
    algebraMap K R (q j.val) + u (j.val.pred j.property)
  let f := MvPolynomial.eval₂Hom (algebraMap K R) c
  let e := CommRingCat.ofHom (f.comp A.symm.toRingHom)
  have at_polynomial (p) : e (A p) = f p :=
    congrArg f (A.symm_apply_apply p)
  have at_constant (a : K) : e (plane_ring B a) = algebraMap K R a := by
    rw [← show A (MvPolynomial.C a) = plane_ring B a from A.commutes a,at_polynomial]
    exact MvPolynomial.eval₂Hom_C _ _ _
  refine ⟨e,?_,?_⟩
  · ext a
    exact at_constant a
  intro k
  let j : {j : Fin 3 // j ≠ 0} := ⟨k.succ,k.succ_ne_zero⟩
  have eq : A (MvPolynomial.X j) = ratio B 0 k.succ le_rfl :=
    (B.mvPolynomialEquivBasicOpen_X 0 j).trans
      (ConcreteCategory.congr_hom ((ℙ).presheaf.map_id (op (chart B 0))) _).symm
  rw [offset,map_sub,at_constant,← eq,at_polynomial]
  simp [f,c,j]
end

section
variable {R K : Type u} [CommRing R] [Field K] [Algebra K R]
    {U : X.Opens}

theorem chart_point (a : IsAffineOpen U) (e : Γ(X,U) ⟶ CommRingCat.of R) :
    ∃ (c : Spec (.of R) ⟶ X) (h : ⊤ ≤ c ⁻¹ᵁ U), evaluateOn c U h = e := by
  refine ⟨Spec.map e ≫ a.fromSpec, by simp [a.fromSpec_preimage_self],?_⟩
  rw [evaluateOn,← Scheme.Hom.appLE_comp_appLE (Spec.map e) a.fromSpec U ⊤ ⊤
    a.fromSpec_preimage_self.ge le_top, a.fromSpec_appLE_self]
  erw [Scheme.Hom.appLE_eq_app (Spec.map e) (U:=⊤),← Scheme.ΓSpecIso_inv_naturality e]
  simp

theorem chart_point_base [X.Over (Spec (.of K))]
    (c : Spec (.of R) ⟶ X) (h : ⊤ ≤ c ⁻¹ᵁ U)
    (e : (X.baseRingToStructurePresheaf K).app (op U) ≫ evaluateOn c U h =
      CommRingCat.ofHom (algebraMap K R)) :
    c ≫ X ↘ Spec (.of K) = Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
  apply AlgebraicGeometry.ext_of_isAffine
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE,evaluateOn,Category.assoc,
    ← Category.assoc _ (c.appLE _ _ _)] at e
  erw [Scheme.Hom.appLE_comp_appLE c (X ↘ Spec (.of K)) ⊤ U ⊤ le_top h] at e
  rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of K)).inv,
    ← Scheme.ΓSpecIso_inv_naturality,← e]
  erw [Scheme.Hom.appLE_eq_app (c ≫ X ↘ Spec (.of K)) (U:=⊤)]
  simp [Scheme.Hom.appTop]
end

section
variable {R K : Type u} [CommRing R] [Field K] [Algebra K R]
    {V : Type u} [AddCommGroup V] [Module K V] (B : Basis (Fin 3) K V)
    (q : Fin 3 → K) (u : Fin 2 → R)

variable [X.Over (Spec (.of R))]
  (G : X ⟶ Proj (homogeneousSubmodule K V))
  (pb : IsPullback G (X ↘ Spec (.of R)) (Proj (homogeneousSubmodule K V) ↘ Spec (.of K))
    (Spec.map (CommRingCat.ofHom (algebraMap K R))))

include pb in
/-- Construct a closed section of the plane over the coefficient ring. -/
theorem translated_point :
    ∃ z : Spec (.of R) ⟶ X,
      IsClosedImmersion z ∧ z ≫ X ↘ Spec (.of R) = 𝟙 _ ∧
      ∃ h : ⊤ ≤ z ⁻¹ᵁ (G ⁻¹ᵁ chart B 0),
        (∀ k, evaluateOn z _ h (G.app (chart B 0) (offset B q k)) = u k) ∧
        ∀ k : Fin 2, evaluateOn z _ h (G.app (chart B 0) (ratio B 0 k.succ le_rfl)) =
          algebraMap K R (q k.succ) + u k := by
  obtain ⟨e,he,ev⟩ := motion_evaluation B q u
  obtain ⟨c,h,hc⟩ := chart_point (isAffineOpen_chart B 0) e
  let z := pb.lift c (𝟙 _) ((chart_point_base (K:=K) c h (by rw [hc]; exact he)).trans
    (Category.id_comp _).symm)
  have left : z ≫ G = c := pb.lift_fst _ _ _
  have right : z ≫ X ↘ Spec (.of R) = 𝟙 _ := pb.lift_snd _ _ _
  have : Module.Finite K V := Module.Finite.of_basis B
  have : IsSeparated (X ↘ Spec (.of R)) := MorphismProperty.of_isPullback pb inferInstance
  have ht : ⊤ ≤ (z ≫ G) ⁻¹ᵁ chart B 0 := by rw [left]; exact h
  refine ⟨z,z.isClosedImmersion_of_comp_eq_id right,right,ht,?_⟩
  have hz : evaluateOn (z ≫ G) _ ht = e := by
    revert ht
    rw [left]
    exact fun _ => hc
  have hv (s : Γ(Proj (homogeneousSubmodule K V),chart B 0)) :
      evaluateOn z (G ⁻¹ᵁ chart B 0) ht (G.app (chart B 0) s) = e s := by
    rw [← hz,evaluateOn,Scheme.Hom.comp_appLE,Category.assoc]
    rfl
  refine ⟨fun k => (hv _).trans (ev k),?_⟩
  intro k
  have hcst : e (plane_ring B (q k.succ)) = algebraMap K R (q k.succ) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) _
  have g := ev k
  rw [offset,map_sub,hcst] at g
  rw [hv,add_comm (algebraMap K R (q k.succ)) (u k)]
  exact sub_eq_iff_eq_add.mp g
end

section
variable {K R : Type u} [Field K] [CommRing R]

theorem coincide_over_point {p : X ⟶ Y} {t : Spec (.of K) ⟶ Y} [Mono t]
    (f g : Spec (.of K) ⟶ X) [IsClosedImmersion f] [IsClosedImmersion g]
    (a : f ≫ p = t) (b : g ≫ p = t) (o : Spec (.of K)) (at_o : f o = g o) :
    f = g := by
  have h : f.ker ≤ g.ker := by
    rw [f.ker_eq_vanishingIdeal_closure_range,g.ker_eq_vanishingIdeal_closure_range]
    have e : (⇑f) = (⇑g) := by
      funext j
      rw [Subsingleton.elim j o]
      exact at_o
    rw [e]
  let l := IsClosedImmersion.lift f g h
  have hl : l ≫ f = g := IsClosedImmersion.lift_fac _ _ _
  have eq : l = 𝟙 _ := by
    rw [← cancel_mono t,Category.id_comp,← a,← Category.assoc,hl,b,a]
  rw [← hl,eq,Category.id_comp]

theorem evaluateOn_spec {S : Type u} [CommRing S] (z : Spec (.of R) ⟶ X)
    (U : X.Opens) (h : ⊤ ≤ z ⁻¹ᵁ U) (f : CommRingCat.of R ⟶ CommRingCat.of S)
    (v : ⊤ ≤ (Spec.map f ≫ z) ⁻¹ᵁ U) :
    evaluateOn (Spec.map f ≫ z) U v = evaluateOn z U h ≫ f := by
  rw [evaluateOn,evaluateOn,← Scheme.Hom.appLE_comp_appLE (Spec.map f) z U ⊤ ⊤ h le_top]
  erw [Scheme.Hom.appLE_eq_app (Spec.map f) (U:=⊤), Category.assoc, Scheme.ΓSpecIso_naturality f]
  rw [Category.assoc]
end

section
variable {R : Type u} [CommRing R] [IsLocalRing R] [Algebra (ResidueField R) R]
   [X.Over (Spec (.of R))] {n : ℕ} (z : Fin n → (Spec (.of R) ⟶ X))
   [∀ i, IsClosedImmersion (z i)] (hz : ∀ i, z i ≫ X ↘ Spec (.of R) = 𝟙 _)
   (o : Spec (.of (ResidueField R)))
   (split : Nested.closedPoint R ≫ Spec.map (CommRingCat.ofHom (algebraMap (ResidueField R) R)) = 𝟙 _)
   (q : Fin n → Fin 3 → ResidueField R) (norm : ∀ i, q i 0 = 1)
   (inj : Function.Injective q)
   (u : Fin n → Fin 2 → maximalIdeal R)
   (U : X.Opens) (f : Fin 2 → Γ(X,U)) (h : ∀ i, ⊤ ≤ (z i) ⁻¹ᵁ U)
   (v : ∀ i k, evaluateOn (z i) _ (h i) (f k) =
     algebraMap (ResidueField R) R (q i k.succ) + (u i k : R))

set_option maxHeartbeats 500000 in
include hz split norm inj v in
/-- Two different normalized points of the chart cannot become the same
central point when the translations belong to the maximal ideal. -/
theorem distinct_specializations :
    Function.Injective (fun i => z i (Nested.closedPoint R o)) := by
  let l := CommRingCat.ofHom (residue R)
  have spl : CommRingCat.ofHom (algebraMap (ResidueField R) R) ≫ l = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_id]
    exact split
  let d (i) := Nested.closedPoint R ≫ z i
  have b (i) : d i ≫ X ↘ Spec (.of R) = Nested.closedPoint R := by
    unfold d
    rw [Category.assoc,hz,Category.comp_id]
  have hu (i) : ⊤ ≤ d i ⁻¹ᵁ U := by
    intro y _
    exact h i (show Nested.closedPoint R y ∈ ⊤ from trivial)
  have ev (i k) : evaluateOn (d i) U (hu i) (f k) = q i k.succ := by
    rw [evaluateOn_spec (z i) U (h i) l (hu i),CommRingCat.comp_apply,v]
    change residue R (algebraMap (ResidueField R) R (q i k.succ) + (u i k : R)) = _
    rw [map_add,(residue_eq_zero_iff _).mpr (u i k).property,add_zero]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom spl) _
  intro i j e
  have : IsClosedImmersion (Nested.closedPoint R) :=
    IsClosedImmersion.spec_of_surjective l IsLocalRing.residue_surjective
  have : ∀ i, IsClosedImmersion (d i) := fun i => by unfold d; infer_instance
  have eq := coincide_over_point (d i) (d j) (b i) (b j) o e
  have aux (w : Spec (.of (ResidueField R)) ⟶ X) (hw : ⊤ ≤ w ⁻¹ᵁ U) (a : d i = w) :
      evaluateOn (d i) U (hu i) = evaluateOn w U hw := by subst w; rfl
  have hv := aux _ (hu j) eq
  apply inj
  funext k
  cases k using Fin.cases with
  | zero => rw [norm,norm]
  | succ k => rw [← ev i k,← ev j k,hv]
end

section
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  [Algebra (ResidueField R) R]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  [X.Over (Spec (.of (ResidueField R)))] [IsAlgClosed (ResidueField R)]
  {V : Type u} [AddCommGroup V] [Module (ResidueField R) V] {n : ℕ}
  (T : BlowupTower (Proj (homogeneousSubmodule (ResidueField R) V)) n X)
  (tower : IsRegularPointTower _ T)
  [T.toBase.IsOver (Spec (.of (ResidueField R)))]
  {Z : Scheme.{u}} [Z.Over (Spec (.of R))]
  (G : Z ⟶ Proj (homogeneousSubmodule (ResidueField R) V))
  (pb : IsPullback G (Z ↘ Spec (.of R))
    (Proj (homogeneousSubmodule (ResidueField R) V) ↘ Spec (.of (ResidueField R)))
    (Spec.map (CommRingCat.ofHom (algebraMap (ResidueField R) R))))
  (base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) =
    Spec.map (CommRingCat.ofHom (algebraMap (ResidueField R) R)))
  (split : closedPoint R ≫ Spec.map (CommRingCat.ofHom (algebraMap (ResidueField R) R)) = 𝟙 _)
  (o : Spec (.of (ResidueField R)))
  (B : Module.Basis (Fin 3) (ResidueField R) V)
  (q : Fin n → Fin 3 → ResidueField R)
  (norm : ∀ i, q i 0 = 1)
  (frame : Frame.Marking (ResidueField R) q)
  (u : Fin n → Fin 2 → maximalIdeal R)
  (inj : Function.Injective q)

set_option maxHeartbeats 600000 in
include tower base norm inj in
/-- Construct the closed moving centres and assemble the fixed slice
whenever the relative blow-up is identified on the special fibre with
the indicated marked tower and its exceptional curves. -/
theorem fixed_frame_sections (par : SliceParameters frame.indices u) :
    ∃ z : Fin n → (Spec (.of R) ⟶ Z),
      (∀ i, IsClosedImmersion (z i)) ∧
      (∀ i, z i ≫ Z ↘ Spec (.of R) = 𝟙 _) ∧
      Function.Injective (fun i => z i (closedPoint R o)) ∧
      (∀ i, ∃ h : ⊤ ≤ (z i) ⁻¹ᵁ (G ⁻¹ᵁ chart B 0),
        ∀ k, evaluateOn (z i) _ h (G.app (chart B 0) (offset B (q i) k)) = (u i k : R)) ∧
      let J := ∏ i, (z i).ker
      ∀ (r : X ⟶ J.blowup),
      IsPullback r T.toBase J.blowupToBase (centralMap pb (closedPoint R) split) →
      ∀ (E : Fin n → X.IdealSheafData),
      (∀ i, (z i).ker.comap (r ≫ J.blowupToBase) = E i) →
      (∀ i, IsIntegral (E i).subscheme) →
      (∀ i, SmoothOfRelativeDimension 1 ((E i).subscheme ↘ Spec (.of (ResidueField R)))) →
      ∀ cartier : ∀ i, (E i).IsEffectiveCartier,
      (∀ i, Coble.SectionCurve.divisor (cartier i) =
        totalClass (line (ResidueField R) V) T 0 (-Pi.single i 1)) →
      IsPullback r (X ↘ Spec (.of (ResidueField R)))
        (J.blowupToBase ≫ Z ↘ Spec (.of R)) (closedPoint R) ∧
      TowerMarks (ResidueField R) r T ∧
      Nonempty (FullMarkedSlice T (J.blowupToBase ≫ Z ↘ Spec (.of R)) r) := by
  choose z ci hz hv using fun i => translated_point B (q i) (fun k => (u i k : R)) G pb
  have : ∀ i, IsClosedImmersion (z i) := ci
  choose h v w using hv
  have distinct := distinct_specializations z hz o split q norm inj u (G ⁻¹ᵁ chart B 0)
    (fun k => G.app _ (ratio B 0 k.succ le_rfl)) h w
  refine ⟨z,ci,hz,distinct,fun i => ⟨h i,v i⟩,?_⟩
  intro J r sq E fibre integral smooth cartier classes
  exact closed_sections T tower G pb base split z hz o distinct rfl sq E fibre integral
    smooth cartier classes B q norm frame u h v par
end

end
end EPI.Incidence.SurfaceTrace
