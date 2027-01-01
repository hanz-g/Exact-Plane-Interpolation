import EPIPaperIActualPlaneChartOneNativeReadback
import EPIPaperIActualPlaneChartZeroSectionReadback
import Mathlib.Algebra.Polynomial.Monic

/-! An actual off-mark principal open on the original X₁ chart, for a
finite roster [1:aᵢ:bᵢ]. This module does not choose a blow-up morphism. -/

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped AlgebraicGeometry BigOperators

namespace EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark

open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.NativeScheme.SectionReadback
open EPIPaperI.ActualPlaneChartZero.NativeScheme.TwistTransition
open EPIPaperI.ActualPlaneChartOne.NativeReadback

noncomputable section
universe u v
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

def finiteVisible {ι : Type v} [Fintype ι] (a : ι → K) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => a i ≠ 0)

private theorem mem_finiteVisible {ι : Type v} [Fintype ι]
    (a : ι → K) (i : ι) : i ∈ finiteVisible a ↔ a i ≠ 0 := by
  classical
  simp [finiteVisible]

def linearNumerator (r : K) : Poly₃ K :=
  MvPolynomial.X (2 : Fin 3) - MvPolynomial.C r * originalX₁ K

private theorem linearNumerator_homogeneous (r : K) :
    (linearNumerator r).IsHomogeneous 1 :=
  (MvPolynomial.isHomogeneous_X K 2).sub (MvPolynomial.isHomogeneous_C_mul_X r 1)

def separatorNumerator {ι : Type v} [Fintype ι] (a b : ι → K) : Poly₃ K :=
  ∏ i ∈ finiteVisible a, linearNumerator (b i / a i)

private theorem separatorNumerator_grade {ι : Type v} [Fintype ι] (a b : ι → K) :
    separatorNumerator a b ∈ grade K (finiteVisible a).card := by
  apply (MvPolynomial.mem_homogeneousSubmodule _ _).2
  have h := MvPolynomial.IsHomogeneous.prod (finiteVisible a)
    (fun i => linearNumerator (b i / a i)) (fun _ => (1 : ℕ))
    (fun i _ => linearNumerator_homogeneous (b i / a i))
  simpa [separatorNumerator] using h

def separatorAffine {ι : Type v} [Fintype ι] (a b : ι → K) : Poly₂ K :=
  evaluation₁ K (separatorNumerator a b)

def separatorSection {ι : Type v} [Fintype ι] (a b : ι → K) :
    Γ(originalPlane K, originalOpen₁ K) :=
  (Proj.awayToSection (grade K) (originalX₁ K)).hom
    (homogeneousFraction₁ K (finiteVisible a).card
      (separatorNumerator a b) (separatorNumerator_grade a b))

/-- The actual ambient open supported inside the original chart D₊(X₁). -/
def offMarkOpen {ι : Type v} [Fintype ι] (a b : ι → K) : (originalPlane K).Opens :=
  (originalPlane K).basicOpen (separatorSection a b)

theorem offMarkOpen_le_X₁ {ι : Type v} [Fintype ι] (a b : ι → K) :
    offMarkOpen a b ≤ originalOpen₁ K :=
  (originalPlane K).basicOpen_le (separatorSection a b)

private theorem evaluation₁_linearNumerator (r : K) :
    evaluation₁ K (linearNumerator r) = MvPolynomial.X (1 : Fin 2) - MvPolynomial.C r := by
  have h₁ : evaluation₁ K (originalX₁ K) = 1 :=
    MvPolynomial.eval₂Hom_X' _ _ (1 : Fin 3)
  have h₂ : evaluation₁ K (MvPolynomial.X (2 : Fin 3)) = MvPolynomial.X (1 : Fin 2) :=
    MvPolynomial.eval₂Hom_X' _ _ (2 : Fin 3)
  have hC : evaluation₁ K (MvPolynomial.C r) = MvPolynomial.C r :=
    MvPolynomial.eval₂Hom_C _ _ r
  simp only [linearNumerator, map_sub, map_mul, h₁, h₂, hC, mul_one]

theorem separatorAffine_literal {ι : Type v} [Fintype ι] (a b : ι → K) :
    separatorAffine a b =
      ∏ i ∈ finiteVisible a, (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (b i / a i)) := by
  simp only [separatorAffine, separatorNumerator, map_prod, evaluation₁_linearNumerator]

def infinitySpecialization (K : Type u) [Field K] : Poly₂ K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then 0 else Polynomial.X)

theorem separator_mod_u_literal_nonzero {ι : Type v} [Fintype ι] (a b : ι → K) :
    infinitySpecialization K (separatorAffine a b) =
      ∏ i ∈ finiteVisible a, (Polynomial.X - Polynomial.C (b i / a i)) ∧
    infinitySpecialization K (separatorAffine a b) ≠ 0 := by
  have hv : infinitySpecialization K (MvPolynomial.X (1 : Fin 2)) = Polynomial.X :=
    (MvPolynomial.aeval_X _ _).trans (ite_eq_right (by decide))
  have hc (r : K) : infinitySpecialization K (MvPolynomial.C r) = Polynomial.C r :=
    MvPolynomial.aeval_C _ r
  have h : infinitySpecialization K (separatorAffine a b) =
      ∏ i ∈ finiteVisible a, (Polynomial.X - Polynomial.C (b i / a i)) := by
    simp only [separatorAffine_literal, map_prod, map_sub, hv, hc]
  refine ⟨h, ?_⟩
  rw [h]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (Polynomial.monic_X_sub_C (b i / a i)).ne_zero

theorem separator_not_mem_u {ι : Type v} [Fintype ι] (a b : ι → K) :
    separatorAffine a b ∉
      Ideal.span (Set.singleton (MvPolynomial.X (0 : Fin 2) : Poly₂ K)) := by
  have hu : infinitySpecialization K (MvPolynomial.X (0 : Fin 2)) = 0 :=
    (MvPolynomial.aeval_X _ _).trans (ite_eq_left rfl)
  have hker : Ideal.span (Set.singleton (MvPolynomial.X (0 : Fin 2) : Poly₂ K)) ≤
      RingHom.ker (infinitySpecialization K).toRingHom := by
    apply Ideal.span_le.mpr
    intro x hx
    have he : x = (MvPolynomial.X (0 : Fin 2) : Poly₂ K) := Set.mem_singleton_iff.mp hx
    exact RingHom.mem_ker.mpr ((congrArg (infinitySpecialization K) he).trans hu)
  intro hx
  exact (separator_mod_u_literal_nonzero a b).2 (RingHom.mem_ker.mp (hker hx))

def pointEval (x y : K) : Poly₂ K →ₐ[K] K :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then x else y)

def affineSpecAt (x y : K) : Spec (CommRingCat.of K) ⟶ affinePlane K :=
  Spec.map (CommRingCat.ofHom (pointEval x y).toRingHom)

def originalPointX₀ (x y : K) : Spec (CommRingCat.of K) ⟶ originalPlane K :=
  affineSpecAt x y ≫ parameterization K

def originalPointX₁ (x y : K) : Spec (CommRingCat.of K) ⟶ originalPlane K :=
  affineSpecAt x y ≫ parameterization₁ K

private theorem comp_top_le {T Y Z : Scheme.{u}} (m : T ⟶ Y) (p : Y ⟶ Z)
    (U : Z.Opens) (hU : p ⁻¹ᵁ U = ⊤) : ⊤ ≤ (m ≫ p) ⁻¹ᵁ U :=
  ((Scheme.Hom.comp_preimage m p U).trans
    ((congrArg (fun V : Y.Opens => m ⁻¹ᵁ V) hU).trans (Scheme.Hom.preimage_top m))).ge

private theorem comp_appLE_point_eval (x y : K) (p : affinePlane K ⟶ originalPlane K)
    (U : (originalPlane K).Opens) (hp : ⊤ ≤ p ⁻¹ᵁ U)
    (hmp : ⊤ ≤ (affineSpecAt x y ≫ p) ⁻¹ᵁ U)
    (s : Γ(originalPlane K, U)) (q : Poly₂ K)
    (h : (p.appLE U ⊤ hp).hom s = (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv.hom q) :
    ((affineSpecAt x y ≫ p).appLE U ⊤ hmp).hom s =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom (pointEval x y q) := by
  let m := affineSpecAt x y
  let e := CommRingCat.ofHom (pointEval x y).toRingHom
  let T := Spec (CommRingCat.of K)
  have hm : m.appLE ⊤ ⊤ le_top = m.appTop := m.appLE_eq_app
  have hc : (m ≫ p).appLE U ⊤ hmp = p.appLE U ⊤ hp ≫ m.appTop := by
    rw [← hm]
    exact (Scheme.Hom.appLE_comp_appLE m p U ⊤ ⊤ hp le_top).symm
  have hn : (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv ≫ m.appTop =
      e ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).inv :=
    (Scheme.ΓSpecIso_inv_naturality e).symm
  refine (congrArg (fun d : Γ(originalPlane K, U) ⟶ Γ(T, ⊤) => d.hom s) hc).trans ?_
  change m.appTop.hom ((p.appLE U ⊤ hp).hom s) = _
  rw [h]
  exact congrArg (fun d : CommRingCat.of (Poly₂ K) ⟶ Γ(T, ⊤) => d.hom q) hn

/-- Marks with a=0 are outside the original X₁ chart, not extra factors of g. -/
theorem originalPointX₀_preimage_X₁_eq_bot (x y : K) (hx : x = 0) :
    (originalPointX₀ x y) ⁻¹ᵁ originalOpen₁ K = ⊥ := by
  let T := Spec (CommRingCat.of K)
  let f := originalPointX₀ x y
  let U := originalOpen K
  let s₀ : Γ(originalPlane K, U) :=
    (Proj.awayToSection (grade K) (planeX₀ K)).hom (coordinateRatio K (0 : Fin 2))
  have hpre : f ⁻¹ᵁ U = ⊤ := top_unique
    (comp_top_le (affineSpecAt x y) (parameterization K) U (preimage_originalOpen K))
  have hbasic : (originalPlane K).basicOpen s₀ = U ⊓ originalOpen₁ K := by
    let j : Fin 3 := (0 : Fin 2).succ
    have hnum : (MvPolynomial.X j : Poly₃ K) ∈ grade K (1 • (1 : ℕ)) :=
      (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X K j)
    change (originalPlane K).basicOpen
      ((Proj.awayToSection (grade K) (planeX₀ K)).hom
        (Away.mk (grade K) (planeX₀_degree K) 1 (MvPolynomial.X j) hnum)) =
        U ⊓ originalOpen₁ K
    have hidx : j = 1 := by decide
    exact ((Proj.basicOpen_awayToSection_mk (𝒜 := grade K)
      (planeX₀_degree K) 1 (MvPolynomial.X j) hnum).trans
      (Proj.basicOpen_mul (grade K) (planeX₀ K) (MvPolynomial.X j))).trans
      (congrArg (fun k : Fin 3 => U ⊓ Proj.basicOpen (grade K)
        (MvPolynomial.X k : Poly₃ K)) hidx)
  have hv : (f.appLE U ⊤ hpre.ge).hom s₀ =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom (pointEval x y (MvPolynomial.X (0 : Fin 2))) :=
    comp_appLE_point_eval x y (parameterization K) U (top_le_preimage_originalOpen K) hpre.ge
      s₀ (MvPolynomial.X (0 : Fin 2)) (parameterization_appLE_coordinateRatio K 0)
  have he : pointEval x y (MvPolynomial.X (0 : Fin 2)) = 0 :=
    (MvPolynomial.aeval_X _ _).trans ((ite_eq_left rfl).trans hx)
  have hz : (f.appLE U ⊤ hpre.ge).hom s₀ = 0 :=
    hv.trans ((congrArg (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom he).trans (map_zero _))
  have hb : T.basicOpen ((f.appLE U ⊤ hpre.ge).hom s₀) =
      f ⁻¹ᵁ originalOpen₁ K := by
    simp only [Scheme.basicOpen_appLE, hbasic, Scheme.Hom.preimage_inf, hpre, top_inf_eq]
  exact hb.symm.trans ((congrArg (fun z : Γ(T, ⊤) => T.basicOpen z) hz).trans (Scheme.basicOpen_zero _ _))

private theorem pointEval_separatorAffine_zero {ι : Type v} [Fintype ι]
    (a b : ι → K) (i : ι) (hi : a i ≠ 0) :
    pointEval (a i)⁻¹ (b i / a i) (separatorAffine a b) = 0 := by
  rw [separatorAffine_literal, map_prod]
  refine Finset.prod_eq_zero ((mem_finiteVisible a i).2 hi) ?_
  have hv : pointEval (a i)⁻¹ (b i / a i) (MvPolynomial.X (1 : Fin 2)) = b i / a i :=
    (MvPolynomial.aeval_X _ _).trans (ite_eq_right (by decide))
  have hc : pointEval (a i)⁻¹ (b i / a i) (MvPolynomial.C (b i / a i)) = b i / a i :=
    MvPolynomial.aeval_C _ _
  simp only [map_sub, hv, hc, sub_self]

/-- Given only the actual cross-chart arrow match for visible marks, the
principal open is disjoint from every original projective mark as a preimage. -/
theorem originalRoster_preimage_offMarkOpen_eq_bot {ι : Type v} [Fintype ι]
    (a b : ι → K)
    (hmatch : ∀ i, a i ≠ 0 →
      originalPointX₀ (a i) (b i) = originalPointX₁ (a i)⁻¹ (b i / a i)) (i : ι) :
    (originalPointX₀ (a i) (b i)) ⁻¹ᵁ offMarkOpen a b = ⊥ := by
  by_cases hi : a i = 0
  · apply le_antisymm ?_ bot_le
    exact ((originalPointX₀ (a i) (b i)).preimage_mono (offMarkOpen_le_X₁ a b)).trans_eq
      (originalPointX₀_preimage_X₁_eq_bot _ _ hi)
  · rw [hmatch i hi]
    let T := Spec (CommRingCat.of K)
    let f := originalPointX₁ (a i)⁻¹ (b i / a i)
    let U := originalOpen₁ K
    let s := separatorSection a b
    have hpre : ⊤ ≤ f ⁻¹ᵁ U := comp_top_le (affineSpecAt (a i)⁻¹ (b i / a i))
      (parameterization₁ K) U (preimage_originalOpen₁ K)
    have hv : (f.appLE U ⊤ hpre).hom s =
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
          (pointEval (a i)⁻¹ (b i / a i) (separatorAffine a b)) :=
      comp_appLE_point_eval (a i)⁻¹ (b i / a i) (parameterization₁ K) U
        (top_le_preimage_originalOpen₁ K) hpre s (separatorAffine a b)
        (parameterization₁_appLE_homogeneousFraction K (finiteVisible a).card
          (separatorNumerator a b) (separatorNumerator_grade a b))
    have hz : (f.appLE U ⊤ hpre).hom s = 0 :=
      hv.trans ((congrArg (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
        (pointEval_separatorAffine_zero a b i hi)).trans (map_zero _))
    have hb : T.basicOpen ((f.appLE U ⊤ hpre).hom s) = f ⁻¹ᵁ offMarkOpen a b :=
      (Scheme.basicOpen_appLE f ⊤ U hpre s).trans (top_inf_eq _)
    change f ⁻¹ᵁ offMarkOpen a b = ⊥
    exact hb.symm.trans ((congrArg (fun z : Γ(T, ⊤) => T.basicOpen z) hz).trans (Scheme.basicOpen_zero _ _))

end
end EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
