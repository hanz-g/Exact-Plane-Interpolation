import EPIPaperICommonMotionProposition26094

/-! # Marked families and the fixed-frame slice (I, Proposition 2.6) Theorem `point_family` separates the two quantifiers. For the second one, work over the fixed-frame affine configuration chart. The last theorem on graph ideals assembles the marks and the full slice, starting with the central marked charts and the equations in the ambient plane family. It does not construct those charts from an abstract tower. -/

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

/-! Which parts of I, Proposition 2.6, are available on an arbitrary marked
family?  The counterexample and the relative-chart calculation here are
independent of the section tests and the Kodaira--Spencer calculation. -/

section
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  {ι : Type*} [Fintype ι] {F : Option (Fin 3) ↪ ι}
  {u : ι → Fin 2 → maximalIdeal R}

/-- The two free coordinates per centre already impose a necessary
dimension bound, even without using any equations of the total space. -/
theorem free_dimension (h : SliceParameters F u) :
    (Fintype.card ι - 4) * 2 ≤ Module.finrank (ResidueField R) (CotangentSpace R) := by
  classical
  have b := h.free.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin,
    Fintype.card_subtype_compl (fun i => i ∈ Set.range F)] at b
  have e : Fintype.card {i : ι // i ∈ Set.range F} = 4 :=
    (Fintype.card_range F).trans (by simp)
  rwa [e] at b

/-- Over a point every displacement vanishes. Four framed centres exhaust
the indices of any such slice. -/
theorem point_at_most_four (m : maximalIdeal R = ⊥) (h : SliceParameters F u) :
    Fintype.card ι ≤ 4 := by
  classical
  have all (i : ι) : i ∈ Set.range F := by
    by_contra hn
    have z : u i 0 = 0 := Subtype.ext (by
      exact m.le (u i 0).property)
    have nz := h.free.ne_zero (⟨i,hn⟩,0)
    exact nz (by simp [z])
  have e : Function.Bijective F := ⟨F.injective,all⟩
  simpa using (Fintype.card_congr (Equiv.ofBijective F e)).symm.le
end

section
variable {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V] {n : ℕ}
  (T : BlowupTower (Proj (homogeneousSubmodule K V)) n X)
  (r : X ⟶ Y)

/-- On a split inclusion of the central fibre every line class extends.
In particular any constant family has the markings needed in 2.6(i,ii). -/
theorem tower_marks_of_retraction (g : Y ⟶ X) (e : r ≫ g = 𝟙 X) :
    TowerMarks K r T := by
  have lift (D : LineBundleClass X) :
      ∃ L : LineBundleClass Y, LineBundleClass.pullback r L = D := by
    refine ⟨LineBundleClass.pullback g D,?_⟩
    rw [LineBundleClass.pullback_comp,e,LineBundleClass.pullback_id]
  exact ⟨lift _,fun _ => lift _⟩
end

section
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  [X.Over (Spec (.of (ResidueField R)))]
  {V : Type u} [AddCommGroup V] [Module (ResidueField R) V] {n : ℕ}
  (T : BlowupTower (Proj (homogeneousSubmodule (ResidueField R) V)) n X)

/-- A genuine smooth proper constant family over a point with its marked
central fibre. Whenever n > 4 the full-slice data on this family are impossible. -/
theorem point_family (m : maximalIdeal R = ⊥) (hn : 4 < n)
    [Smooth (X ↘ Spec (.of (ResidueField R)))]
    [IsProper (X ↘ Spec (.of (ResidueField R)))] :
    let p := (X ↘ Spec (.of (ResidueField R))) ≫ closedPoint R
    Smooth p ∧ IsProper p ∧
    IsPullback (𝟙 X) (X ↘ Spec (.of (ResidueField R))) p (closedPoint R) ∧
    TowerMarks (ResidueField R) (𝟙 X) T ∧
    IsEmpty (FullMarkedSlice T p (𝟙 X)) := by
  have I : IsIso (closedPoint R) := by
    have bij : Function.Bijective (residue R) :=
      ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (by rw [ker_residue,m]),residue_surjective⟩
    have : IsIso (CommRingCat.ofHom (residue R)) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr bij
    unfold EPI.Incidence.NormalDirections.Nested.closedPoint
    infer_instance
  refine ⟨inferInstance,inferInstance,IsPullback.of_horiz_isIso ⟨by simp⟩,
    tower_marks_of_retraction T _ (𝟙 X) (by simp),⟨fun H => ?_⟩⟩
  have t := point_at_most_four m H.relative.coordinates
  exact hn.not_ge (by simpa using t)
end


section
/-! Coordinates of the fixed-frame configuration space. Every assignment
of infinitesimal velocities extends across any localization of the
polynomial chart at which all the displacement functions vanish. -/
open TrivSqZeroExt
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  (k : Type*) [CommRing k] {σ : Type*} [Algebra (MvPolynomial σ k) R]
  (S : Submonoid (MvPolynomial σ k)) [IsLocalization S R]
  (u : σ → maximalIdeal R)
  (coord : ∀ j, (u j : R) = algebraMap (MvPolynomial σ k) R (MvPolynomial.X j))

include S coord in
theorem polynomial_motion (c : σ → ResidueField R) :
    ∃ v : Module.Dual (ResidueField R) (CotangentSpace R),
      ∀ j, v ((maximalIdeal R).toCotangent (u j)) = c j := by
  let K := ResidueField R
  let g := algebraMap (MvPolynomial σ k) R
  let q := (residue R).comp g
  let f : MvPolynomial σ k →+* DualNumber K :=
    MvPolynomial.eval₂Hom ((inlHom K K).comp (q.comp MvPolynomial.C))
      (fun j => inr (c j))
  let π : DualNumber K →+* K := (fstHom K K K).toRingHom
  have vars (j) : f (MvPolynomial.X j) = inr (c j) := MvPolynomial.eval₂Hom_X' _ _ _
  have H : π.comp f = q := by
    apply MvPolynomial.ringHom_ext
    · intro x
      rw [RingHom.comp_apply]
      unfold f
      rw [MvPolynomial.eval₂Hom_C]
      rfl
    · intro j
      rw [RingHom.comp_apply, vars]
      change 0 = residue R (algebraMap (MvPolynomial σ k) R (MvPolynomial.X j))
      rw [← coord]
      exact ((residue_eq_zero_iff _).mpr (u j).property).symm
  have units (z : S) : IsUnit (f z) := by
    rw [isUnit_iff_isUnit_fst]
    change IsUnit ((π.comp f) z)
    rw [H]
    exact (IsLocalization.map_units R z).map (residue R)
  let F : R →+* DualNumber K := IsLocalization.lift units
  have a (x) : F (g x) = f x := IsLocalization.lift_eq units x
  have e : π.comp F = residue R := by
    apply IsLocalization.ringHom_ext S
    refine DFunLike.ext _ _ fun x => ?_
    change π (F (g x)) = q x
    rw [a,← H]
    rfl
  refine ⟨directionOf F (fun x => DFunLike.congr_fun e x),fun j => ?_⟩
  change (F (u j : R)).snd = c j
  rw [coord]
  exact (congrArg TrivSqZeroExt.snd ((a _).trans (vars j))).trans (snd_inr _ _)

include S coord in
theorem polynomial_independent :
    LinearIndependent (ResidueField R) (fun j => (maximalIdeal R).toCotangent (u j)) := by
  classical
  choose v hv using fun (i : σ) => polynomial_motion k S u coord
    (fun j => if i = j then 1 else 0)
  exact LinearIndependent.of_pairwise_dual_eq_zero_one _ v
    (fun i j h => (hv i j).trans (by simp [h])) (fun i => (hv i i).trans (by simp))
end

section
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (k : Type*) [CommRing k] {ι : Type*} (F : Option (Fin 3) ↪ ι)
    (u : ι → Fin 2 → maximalIdeal R)
    [Algebra (MvPolynomial ({i // i ∉ Set.range F} × Fin 2) k) R]

theorem polynomial_slice
    (S : Submonoid (MvPolynomial ({i // i ∉ Set.range F} × Fin 2) k))
    [IsLocalization S R] (fixed : ∀ j a, u (F j) a = 0)
    (free : ∀ z : {i // i ∉ Set.range F} × Fin 2,
      (u z.1.val z.2 : R) = algebraMap _ R (MvPolynomial.X (R := k) z)) :
    SliceParameters F u :=
  ⟨fixed, polynomial_independent k S (fun z => u z.1.val z.2) free⟩
end


section
variable {S : Scheme.{u}} {n : ℕ}
open AlgebraicGeometry.Scheme.IdealSheafData

/-- The blowup of the product principalizes each factor separately.
Disjointness is not needed for this part. -/
theorem factor_cartier {D : Fin n → S.IdealSheafData} {J : S.IdealSheafData}
    (e : J = ∏ i, D i) (i : Fin n) :
    ((D i).comap J.blowupToBase).IsEffectiveCartier := by
  have t := J.isEffectiveCartier_comap_blowupToBase
  have s : J = D i * ∏ j ∈ Finset.univ.erase i, D j :=
    e.trans (Finset.mul_prod_erase Finset.univ D (Finset.mem_univ i)).symm
  have b : ((D i).comap J.blowupToBase *
      (∏ j ∈ Finset.univ.erase i, D j).comap J.blowupToBase).IsEffectiveCartier := by
    rw [← comap_mul,← s]
    exact t
  exact b.of_mul_left

theorem total_inverse (L : LineBundleClass S) (T : BlowupTower S n X)
    (m : Fin n → ℤ) :
    totalClass L T 0 (-m) = (totalClass L T 0 m)⁻¹ := by
  induction T with
  | nil => simp [totalClass]
  | @snoc k Z T I ih =>
    rw [totalClass_step,totalClass_step]
    change LineBundleClass.pullback I.blowupToBase
        (totalClass L T 0 (-(fun i => m i.succ))) *
        I.blowupExceptionalClass ^ (- -m 0) = _
    rw [ih,LineBundleClass.pullback_inv, zpow_neg _ (-m 0),mul_inv]

variable {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V]
  (T : BlowupTower (Proj (homogeneousSubmodule K V)) n X)
  {D : Fin n → S.IdealSheafData} {J : S.IdealSheafData}
  {r : X ⟶ J.blowup}
  (G : S ⟶ Proj (homogeneousSubmodule K V))
  (hg : (r ≫ J.blowupToBase) ≫ G = T.toBase)
  (E : Fin n → X.IdealSheafData)
  (c : ∀ i, (E i).IsEffectiveCartier)
  (cl : ∀ i, Coble.SectionCurve.divisor (c i) =
    totalClass (line K V) T 0 (-Pi.single i 1))

theorem restrict_ideal_mark (A : Y.IdealSheafData) (h : A.IsEffectiveCartier)
    (g : X ⟶ Y) (I : X.IdealSheafData) (d : I.IsEffectiveCartier)
    (a : A.comap g = I) :
    LineBundleClass.pullback g (mk h.toInvertibleSheaf) =
      (Coble.SectionCurve.divisor d)⁻¹ := by
  subst I
  rw [h.pullback_mk_toInvertibleSheaf d, Coble.SectionCurve.divisor, inv_inv]

include hg cl in
/-- The standard marks follow from the blowdown and the identification of
the central exceptional ideals. The sign of the exceptional mark matters. -/
theorem tower_marks_of_graphs (e : J = ∏ i, D i)
    (fibre : ∀ i, (D i).comap (r ≫ J.blowupToBase) = E i) :
    TowerMarks K r T := by
  constructor
  · refine ⟨LineBundleClass.pullback J.blowupToBase
      (LineBundleClass.pullback G (line K V)),?_⟩
    rw [LineBundleClass.pullback_comp,LineBundleClass.pullback_comp,hg,total_line]
  · intro i
    have hi := factor_cartier e i
    refine ⟨mk hi.toInvertibleSheaf,?_⟩
    have f := fibre i
    rw [comap_comp] at f
    rw [restrict_ideal_mark _ hi r _ (c i) f,cl,total_inverse,inv_inv]
end


section
/-! A local computation on the total space. No domain or flatness hypothesis
on the total-space local ring is used. -/
theorem lift_ratio {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) [IsLocalHom f]
    (x y : A) (t : B) (reg : IsLeftRegular (f x)) (red : f y = t * f x)
    (pr : (Ideal.span ({x,y} : Set A)).IsPrincipal) :
    ∃ T : A, f T = t ∧ y = T * x := by
  obtain ⟨z,hz⟩ := pr.principal
  change (Ideal.span ({x,y} : Set A)) = Ideal.span ({z} : Set A) at hz
  have hz' : z ∈ Ideal.span ({x,y} : Set A) := by
    rw [hz]; exact Ideal.subset_span (by simp)
  obtain ⟨c,d,e⟩ := Ideal.mem_span_pair.mp hz'
  have hzdiv (a : A) (ha : a ∈ ({x,y} : Set A)) : z ∣ a :=
    Ideal.mem_span_singleton.mp (hz ▸ (Ideal.subset_span ha : a ∈ Ideal.span ({x,y} : Set A)))
  obtain ⟨a,ha⟩ := hzdiv x (by simp)
  obtain ⟨b,hb⟩ := hzdiv y (by simp)
  have eq : f z = (f c + f d * t) * f x := by
    rw [← e,map_add,map_mul,map_mul,red,add_mul,mul_assoc]
  have u : IsUnit a := by
    apply isUnit_of_map_unit f a
    apply isUnit_iff_dvd_one.mpr
    refine ⟨f c + f d * t,reg ?_⟩
    change f x * 1 = f x * (f a * (f c + f d * t))
    rw [mul_one, mul_comm (f a), ← mul_assoc, mul_comm (f x), ← eq, ← map_mul, ← ha]
  obtain ⟨v,hv⟩ := (u.dvd : a ∣ b)
  have yx : y = v * x := by rw [hb,hv,ha]; ring
  refine ⟨v,reg ?_,yx⟩
  change f x * f v = f x * t
  rw [mul_comm (f x),← map_mul,← yx,red,mul_comm]
end

section
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
    {Z : Scheme.{u}} (p : Z ⟶ Spec (.of R))
    [X.Over (Spec (.of (ResidueField R)))] {r : X ⟶ Z}
    (b : IsPullback r (X ↘ Spec (.of (ResidueField R))) p (closedPoint R))

include b in
theorem displacement_vanishes (x : X) (u : maximalIdeal R) :
    r.stalkMap x (scalarGerm (r x) (baseEquation p u)) = 0 := by
  have w : r.appTop (baseEquation p u) = 0 := by
    have := fibre_closed_point p b
    exact (Scheme.IdealSheafData.ofIdealTop_le_ker_iff r _).mp (fibre_equations p b).ge
      (Ideal.subset_span ⟨u,rfl⟩)
  refine (r.germ_stalkMap_apply ⊤ x trivial (baseEquation p u)).trans ?_
  change scalarGerm x (r.appTop (baseEquation p u)) = 0
  rw [w]
  exact map_zero _

variable [Y.Over (Spec (.of (ResidueField R)))] (G : Z ⟶ Y)
    {π : X ⟶ Y} (hg : r ≫ G = π)
    {ι : Type*} (E : ι → X.IdealSheafData)
    (a : axesOn E (baseForms (ResidueField R) π))
    (i : ι) (y : (E i).subscheme) (P : PointChart (ResidueField R) π E a i y)
    (u : Fin 2 → maximalIdeal R)

/-- The pulled-back, translated point ideal. No relative slope, local
coordinate on the total space, or tangent vector is specified. -/
def shiftedCentre : Ideal (Z.presheaf.stalk (r ((E i).subschemeι y))) :=
  let x := (E i).subschemeι y
  let w := fun k => totalGerm r G hg x (P.w k) - scalarGerm (r x) (baseEquation p (u k))
  Ideal.span {w (P.σ 0),w (P.σ 1)}

include b in
theorem incidence_of_principal [IsIntegral X]
    (h : (shiftedCentre p G hg E a i y P u).IsPrincipal) :
    incidence (ResidueField R) G hg E a i y P (fun k => baseEquation p (u k)) := by
  let x := (E i).subschemeι y
  let w := fun k => totalGerm r G hg x (P.w k) - scalarGerm (r x) (baseEquation p (u k))
  have w0 (k) : (r.stalkMap x).hom (w k) = π.stalkMap x (P.w k) := by
    change r.stalkMap x (_ - _) = _
    rw [map_sub,totalGerm_restrict,displacement_vanishes p b,sub_zero]
  apply lift_ratio (r.stalkMap x).hom (w (P.σ 0)) (w (P.σ 1)) P.t _ _ h
  · rw [w0,P.first]
    exact d_regular (ResidueField R) _ _ (P.dx.symm ▸ P.top.ne_zero 0)
  · rw [w0,w0,P.first,P.second]
end


section
/-! The usual blowup of the union of the graphs. The input equation is now
an equation on the ambient plane family, before blowing up. -/
variable {R : Type u} [CommRing R] [IsRegularLocalRing R] {Z W : Scheme.{u}}
  (p : Z ⟶ Spec (.of R)) (g : W ⟶ Z)
  [X.Over (Spec (.of (ResidueField R)))] {r : X ⟶ W}
  [Y.Over (Spec (.of (ResidueField R)))]
  (G : Z ⟶ Y) {π : X ⟶ Y}
  (hg : (r ≫ g) ≫ G = π)
  {ι : Type*} (E : ι → X.IdealSheafData)
  (a : axesOn E (baseForms (ResidueField R) π))
  (i : ι) (y : (E i).subscheme) (P : PointChart (ResidueField R) π E a i y)
  (u : Fin 2 → maximalIdeal R)

theorem pull_shifted :
    (shiftedCentre p G hg E a i y P u).map
      (g.stalkMap (r ((E i).subschemeι y))).hom =
    shiftedCentre (g ≫ p) (g ≫ G) ((Category.assoc _ _ _).symm.trans hg) E a i y P u := by
  let x := (E i).subschemeι y
  have eq (k : Fin 2) :
      totalGerm r g rfl x
        (totalGerm (r ≫ g) G hg x (P.w k) - scalarGerm ((r ≫ g) x) (baseEquation p (u k))) =
      totalGerm r (g ≫ G) ((Category.assoc _ _ _).symm.trans hg) x (P.w k) -
        scalarGerm (r x) (baseEquation (g ≫ p) (u k)) := by
    rw [map_sub]
    refine congrArg₂ (fun w z => w - z) (totalGerm_comp r g G rfl hg _ x (P.w k)) ?_
    refine (totalGerm_scalar r g rfl x (baseEquation p (u k))).trans ?_
    have v : g.appTop (baseEquation p (u k)) = baseEquation (g ≫ p) (u k) := by
      unfold baseEquation baseScalar
      rw [Scheme.Hom.comp_appTop]
      rfl
    rw [v]
  refine (Ideal.map_span (totalGerm r g rfl x) _).trans ?_
  simp only [Set.image_insert_eq, Set.image_singleton]
  rw [eq,eq]
  rfl
end

section
variable {R : Type u} [CommRing R] [IsRegularLocalRing R] {Z : Scheme.{u}}
  (p : Z ⟶ Spec (.of R)) (J : Z.IdealSheafData)
  [X.Over (Spec (.of (ResidueField R)))] [IsIntegral X] {r : X ⟶ J.blowup}
  (b : IsPullback r (X ↘ Spec (.of (ResidueField R))) (J.blowupToBase ≫ p) (closedPoint R))
  [Y.Over (Spec (.of (ResidueField R)))] (G : Z ⟶ Y)
  {π : X ⟶ Y} (hg : (r ≫ J.blowupToBase) ≫ G = π)
  {n : ℕ} {D : Fin n → Z.IdealSheafData} (E : Fin n → X.IdealSheafData)
  (a : axesOn E (baseForms (ResidueField R) π)) (F : Option (Fin 3) ↪ Fin n)
  (u : Fin n → Fin 2 → maximalIdeal R)

include b in
/-- The fixed slice on the actual relative blowup. The central charts and
the ordinary ideal of the moving centres in the ambient plane suffice.
The incidence equation on the total space is a conclusion. -/
theorem fixedSlice_of_graph_ideal (e : J = ∏ i, D i) (par : SliceParameters F u)
    (graphs : ∀ (i : Fin n) (y : (E i).subscheme),
      ∃ P : PointChart (ResidueField R) π E a i y,
        (D i).stalkIdeal ((r ≫ J.blowupToBase) ((E i).subschemeι y)) =
          shiftedCentre p G hg E a i y P (u i)) :
    FixedSlice (J.blowupToBase ≫ p) (J.blowupToBase ≫ G)
      ((Category.assoc _ _ _).symm.trans hg) E a F u := by
  refine ⟨par,fun i y => ?_⟩
  obtain ⟨P,h⟩ := graphs i y
  refine ⟨P,incidence_of_principal _ b _ _ _ _ _ _ P (u i) ?_⟩
  obtain ⟨v,_,hv⟩ := (factor_cartier e i).exists_stalkIdeal_eq_span_singleton
    (r ((E i).subschemeι y))
  rw [Scheme.IdealSheafData.stalkIdeal_comap] at hv
  change ((D i).stalkIdeal ((r ≫ J.blowupToBase) ((E i).subschemeι y))).map _ = _ at hv
  rw [h] at hv
  refine ⟨v,?_⟩
  exact (pull_shifted p J.blowupToBase G hg E a i y P (u i)).symm.trans hv
end


section
variable {Z : Scheme.{u}} {n : ℕ} {D : Fin n → Z.IdealSheafData}
  {J : Z.IdealSheafData} {r : X ⟶ J.blowup} {π : X ⟶ Y} {s : Y ⟶ Z}
  (sq : IsPullback r π J.blowupToBase s) (e : J = ∏ i, D i)
  (E : Fin n → X.IdealSheafData)
  (fibre : ∀ i, (D i).comap (r ≫ J.blowupToBase) = E i)

include sq e fibre in
/-- Outside the marked exceptional loci, openness follows by base change
from the complement of the centre in the ambient blowup. -/
theorem open_away (x : X) (away : ∀ i, x ∉ Set.range (E i).subschemeι) :
    openAt π x := by
  let U := (J.comap J.blowupToBase).support.compl
  have a : ∀ i, (r ≫ J.blowupToBase) x ∉ (D i).support := by
    intro i
    specialize away i
    rw [(E i).range_subschemeι,← fibre i,Scheme.IdealSheafData.support_comap] at away
    exact away
  have b (t : Finset (Fin n)) :
      (r ≫ J.blowupToBase) x ∉ t.sup (fun i => (D i).support) := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sup_empty]; exact fun h => h
    | @insert j t h ih =>
      rw [Finset.sup_insert]
      exact fun w => Or.elim w (a j) ih
  refine ⟨r ⁻¹ᵁ U,?_,MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    ((isPullback_morphismRestrict r U).paste_vert sq)
    J.isOpenImmersion_compl_support_ι_comp_blowupToBase⟩
  rw [Scheme.Hom.mem_preimage]
  change r x ∉ (J.comap J.blowupToBase).support
  rw [Scheme.IdealSheafData.support_comap]
  change (r ≫ J.blowupToBase) x ∉ J.support
  exact (show J.support = Finset.univ.sup (fun i => (D i).support) by
    rw [e,Scheme.IdealSheafData.support_finset_prod]) ▸ b Finset.univ
end


section
variable {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V]
  [X.Over (Spec (.of K))] {n : ℕ} (B : Module.Basis (Fin 3) K V)
  (π : X ⟶ Proj (homogeneousSubmodule K V)) [π.IsOver (Spec (.of K))]
  (E : Fin n → X.IdealSheafData) (a : axesOn E (baseForms K π))
  (q : Fin n → Fin 3 → K)

/-- On the central plane use the two affine ratios translated by the
coordinates of the marked centre. -/
def centred (i : Fin n) (y : (E i).subscheme) (P : PointChart K π E a i y) : Prop :=
  let x := (E i).subschemeι y
  ∃ h : π x ∈ chart B 0, ∀ k : Fin 2,
    P.w k = ratioGerm B 0 k.succ (π x) h - algebraMap K _ (q i k.succ)

theorem affine_of_centred (normalized : ∀ i, q i 0 = 1)
    (charts : ∀ i y, ∃ P, centred B π E a q i y P) :
    AffineCentres B π E a q := by
  refine ⟨normalized,fun i y => ?_⟩
  obtain ⟨P,h,w⟩ := charts i y
  let x := (E i).subschemeι y
  have z : (E i).subschemeι.stalkMap y (equation (E i) x P.s) = 0 := by
    change equation (E i) x P.s ∈ RingHom.ker ((E i).subschemeι.stalkMap y).hom
    rw [Scheme.Hom.ker_stalkMap_of_isClosedImmersion,(E i).ker_subschemeι,
      generator_ideal (E i) _ P.generator]
    exact Ideal.subset_span (Set.mem_singleton _)
  have vanish (k) : targetValue π E i y (P.w k) = 0 := by
    obtain ⟨j,rfl⟩ := P.σ.surjective k
    change (E i).subschemeι.stalkMap y (π.stalkMap x (P.w (P.σ j))) = 0
    fin_cases j
    · rw [show (⟨0,by decide⟩ : Fin 2) = 0 from rfl,P.first]
      exact z
    · rw [show (⟨1,by decide⟩ : Fin 2) = 1 from rfl,P.second,map_mul,z,mul_zero]
  refine ⟨h,?_,fun k => ?_⟩
  · intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [normalized,ratioGerm,ratio_self,map_one,map_one,map_one]
    · specialize vanish k
      rw [w,map_sub,targetValue_scalar] at vanish
      exact sub_eq_zero.mp vanish
  · rw [P.axes k,P.base_eq,w]
    unfold downForm infinitesimal
    rw [map_sub,Derivation.map_algebraMap,sub_zero]
end


section
/-! Assembly on one and the same ordered family. -/
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  [X.Over (Spec (.of (ResidueField R)))] [IsIntegral X]
  {V : Type u} [AddCommGroup V] [Module (ResidueField R) V] {n : ℕ}
  (T : BlowupTower (Proj (homogeneousSubmodule (ResidueField R) V)) n X)
  [T.toBase.IsOver (Spec (.of (ResidueField R)))]
  {Z : Scheme.{u}} (p : Z ⟶ Spec (.of R))
  (G : Z ⟶ Proj (homogeneousSubmodule (ResidueField R) V))
  (s : Proj (homogeneousSubmodule (ResidueField R) V) ⟶ Z)
  (hG : G ≫ (Proj (homogeneousSubmodule (ResidueField R) V)) ↘
    Spec (.of (ResidueField R)) = p ≫ (Spec (.of R)) ↘ Spec (.of (ResidueField R)))
  (b₀ : IsPullback s ((Proj (homogeneousSubmodule (ResidueField R) V)) ↘
    Spec (.of (ResidueField R))) p (closedPoint R))
  {D : Fin n → Z.IdealSheafData} {J : Z.IdealSheafData} (e : J = ∏ i, D i)
  {r : X ⟶ J.blowup}
  (sq : IsPullback r T.toBase J.blowupToBase s)
  (hg : (r ≫ J.blowupToBase) ≫ G = T.toBase)
  (E : Fin n → X.IdealSheafData)
  (fibre : ∀ i, (D i).comap (r ≫ J.blowupToBase) = E i)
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
  (a : axesOn E (baseForms (ResidueField R) T.toBase))
  (u : Fin n → Fin 2 → maximalIdeal R)
  (graphs : ∀ i (y : (E i).subscheme), ∃ P : PointChart (ResidueField R) T.toBase E a i y,
    centred B T.toBase E a q i y P ∧
    (D i).stalkIdeal ((r ≫ J.blowupToBase) ((E i).subschemeι y)) =
      shiftedCentre p G hg E a i y P (u i))

include hG b₀ sq e fibre integral smooth classes norm graphs in
/-- From the relative blowup of the graph ideals to the two distinct inputs
of Proposition 2.6. The hypotheses concern the ambient plane, its centres,
and central point charts. In particular neither a relative blowup chart
nor a Kodaira--Spencer condition is needed. -/
theorem graph_family (par : SliceParameters frame.indices u) :
    IsPullback r (X ↘ Spec (.of (ResidueField R))) (J.blowupToBase ≫ p) (closedPoint R) ∧
    TowerMarks (ResidueField R) r T ∧
    Nonempty (FullMarkedSlice T (J.blowupToBase ≫ p) r) := by
  have b := sq.paste_vert b₀
  rw [comp_over] at b
  refine ⟨b,tower_marks_of_graphs T G hg E cartier classes e fibre,?_⟩
  have aff := affine_of_centred B T.toBase E a q norm (fun i y =>
    (graphs i y).imp (fun _ h => h.1))
  have rel := fixedSlice_of_graph_ideal p J b G hg E a frame.indices u e par
    (fun i y => (graphs i y).imp (fun _ h => h.2))
  exact ⟨{
    exceptional := E
    integral := integral
    smooth := smooth
    cartier := cartier
    classes := classes
    axes := a
    away := open_away sq e E fibre
    basis := B
    points := q
    affine := aff
    frame := frame
    blowdown := J.blowupToBase ≫ G
    restricts := (Category.assoc _ _ _).symm.trans hg
    commutes := by rw [Category.assoc,hG,Category.assoc]
    offsets := u
    relative := rel
  }⟩
end


section
attribute [local instance 3000] groupModule
variable {R : Type u} [CommRing R] [IsRegularLocalRing R] [IsAlgClosed (ResidueField R)]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))
  (base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) = Spec.map (CommRingCat.ofHom s))
  (p : Y ⟶ Spec (.of R)) [Smooth p] [X.Over (Spec (.of (ResidueField R)))] {r : X ⟶ Y}
  (b : IsPullback r (X ↘ Spec (.of (ResidueField R))) p (closedPoint R))
  {V : Type u} [AddCommGroup V] [Module (ResidueField R) V] {n : ℕ}
  (hV : Module.finrank (ResidueField R) V = 3)
  (T : BlowupTower (Proj (homogeneousSubmodule (ResidueField R) V)) n X)
  (hT : IsRegularPointTower _ T)
  [T.toBase.IsOver (Spec (.of (ResidueField R)))]
include s hs base hV hT in
/-- Extract the actual surjectivity conclusion without any test divisor. -/
theorem FullMarkedSlice.ks_onto (H : FullMarkedSlice T p r) :
    let M := marked_plane (ResidueField R) hV T hT
    letI := M.2.1
    letI := M.2.2.1
    letI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of (ResidueField R)))
    Subsingleton (Cohomology (tangent (ResidueField R) X) 2) ∧
    Function.Surjective (kodairaSpencer (ResidueField R) (closedPoint R) p b) := by
  have M := marked_plane (ResidueField R) hV T hT
  have := M.1
  have := M.2.1
  have := M.2.2.1
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of (ResidueField R)))
  have := H.integral
  have := H.smooth
  have m := slice_translations s hs base p b H.blowdown H.restricts H.exceptional
    H.axes H.frame.indices H.offsets H.relative
  exact marked_KS hV T hT H.exceptional H.cartier H.classes H.axes (H.atlas T p r)
    H.basis H.points H.affine H.frame (closedPoint R) p b H.blowdown H.restricts H.commutes m
end

end
end EPI.Incidence.SurfaceTrace
