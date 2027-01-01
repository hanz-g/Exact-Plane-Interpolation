import EPIActualNativeFirstHomogeneousZeroCentre
import EPIActualNativeProjectivePointHomogeneousIdeal
import Mathlib.RingTheory.Polynomial.Ideal

/-! On the actual polynomial projective parameter family, the fixed
degree-one equations for a rational mark at parameter zero cut out
the same scheme ideal on every genuine standard affine chart. -/
namespace EPI.ActualNativeProjectiveZeroCentreChart
open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open EPI.ActualNativeProjectiveNormalizedPointIdeal EPI.ActualNativeProjectivePointNormalization
open EPI.ActualNativeProjectivePointHomogeneousIdeal EPI.ActualNativeFirstHomogeneousZeroCentre
open EPI.ActualPolynomialProjectiveBaseChange EPI.ActualNativeHomogeneousCenterProductOverlap
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type w} (k : Type (max u w)) [Field k]
local notation "G" => (MvPolynomial.homogeneousSubmodule σ k)
local notation "Gₜ" => (MvPolynomial.homogeneousSubmodule σ (Polynomial k))
local notation "H" b:arg => (Away G (MvPolynomial.X b))
local notation "Hₜ" b:arg => (Away Gₜ (MvPolynomial.X b))
local notation "f" => (nativePolynomialProjectiveScalarGradedMap σ k (Polynomial k))
local notation "ρ" => (nativePolynomialProjectiveScalarProjection σ k (Polynomial k))

private theorem scalar_chart_arrow_of_coordinate (b : σ) (s : MvPolynomial σ (Polynomial k))
    (hs : f (MvPolynomial.X b) = s) (hd : s ∈ Gₜ 1)
    (hP : Submonoid.powers (MvPolynomial.X b : MvPolynomial σ k) ≤
        (Submonoid.powers s).comap f) :
    Proj.awayι Gₜ s hd Nat.one_pos ≫ ρ =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map f hP)) ≫
        nativePointCoordinateChart k b := by
  subst s
  exact Proj.awayι_comp_map f (native_polynomial_projective_scalar_relevant σ k (Polynomial k))
    Nat.one_pos (MvPolynomial.X b) (MvPolynomial.X_mem_homogeneousSubmodule b)

/-- Exact scalar-extension arrow on the same standard affine chart, with
the actual degree-zero ring map used by the homogeneous centre. -/
theorem actual_native_projective_zero_centre_scalar_chart_arrow (b : σ) :
    Proj.awayι Gₜ (MvPolynomial.X b) (MvPolynomial.X_mem_homogeneousSubmodule b)
      Nat.one_pos ≫ ρ =
      Spec.map (CommRingCat.ofHom (nativeFirstZeroCentreScalarChartMap (k := k) b)) ≫
        nativePointCoordinateChart k b := by
  have hs : f (MvPolynomial.X b) = MvPolynomial.X b := MvPolynomial.map_X _ _
  have hP : Submonoid.powers (MvPolynomial.X b : MvPolynomial σ k) ≤
      (Submonoid.powers (MvPolynomial.X b : MvPolynomial σ (Polynomial k))).comap f := by
    rintro _ ⟨n,rfl⟩
    exact ⟨n, by rw [map_pow,hs]⟩
  exact scalar_chart_arrow_of_coordinate k b (MvPolynomial.X b) hs
    (MvPolynomial.X_mem_homogeneousSubmodule b) hP

/-- Literal standard affine chart of projective space over k[t]. -/
def nativeZeroCentreCoordinateChart (b : σ) : Spec (CommRingCat.of (Hₜ b)) ⟶ Proj Gₜ :=
  Proj.awayι Gₜ (MvPolynomial.X b) (MvPolynomial.X_mem_homogeneousSubmodule b) Nat.one_pos

private theorem zero_parameter_kernel (L : Type u) [Field L] :
    (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id L) (0 : L)))).ker = Scheme.IdealSheafData.ofIdealTop
      ((Ideal.span ({Polynomial.X} : Set (Polynomial L))).map
        (Scheme.ΓSpecIso (CommRingCat.of (Polynomial L))).inv.hom) := by
  have h : RingHom.ker (Polynomial.evalRingHom (0 : L)) =
      Ideal.span ({Polynomial.X} : Set (Polynomial L)) := by
    rw [Polynomial.ker_evalRingHom, Polynomial.C_0, sub_zero]
  exact (Scheme.Hom.ker_Spec_map (CommRingCat.ofHom
    (Polynomial.eval₂RingHom (RingHom.id L) (0 : L)))).trans
    (congrArg (fun J : Ideal (Polynomial L) => Scheme.IdealSheafData.ofIdealTop
      (J.map (Scheme.ΓSpecIso (CommRingCat.of (Polynomial L))).inv.hom)) h)

/-- One fixed homogeneous list for the same point, on every actual
chart. Scheme equality, not only equality of geometric supports. -/
theorem actual_native_projective_zero_centre_chart_ideal
    (p : Spec (CommRingCat.of k) ⟶ Proj G)
    (hp : p ≫ Proj.toSpecCoeff G = 𝟙 (Spec (CommRingCat.of k))) :
    ∃ (l : σ) (a : σ → k), a l = 1 ∧
      ∀ b : σ,
       (p.ker.comap ρ ⊔ (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k)))).ker.comap (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ (Polynomial k)))).comap
          (nativeZeroCentreCoordinateChart k b) =
        Scheme.IdealSheafData.ofIdealTop
          ((Ideal.span ((⇑(nativeCenterChartEval (Polynomial k) b)) ''
              nativeFirstZeroCentreForms a l)).map
            (Scheme.ΓSpecIso (CommRingCat.of (Hₜ b))).inv.hom) := by
  obtain ⟨l,a,ha,hP⟩ := actual_native_projective_point_homogeneous_ideal k p hp
  refine ⟨l,a,ha,?_⟩
  intro b
  let J : Ideal (H b) := Ideal.span (Set.range (nativePointLinearFormChart a l b))
  let jf : H b →+* Hₜ b := nativeFirstZeroCentreScalarChartMap (k := k) b
  let U := nativeZeroCentreCoordinateChart k b
  have hρ : U ≫ ρ = Spec.map (CommRingCat.ofHom jf) ≫ nativePointCoordinateChart k b :=
    actual_native_projective_zero_centre_scalar_chart_arrow k b
  have hβ : U ≫ (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ (Polynomial k))) = Spec.map (CommRingCat.ofHom (nativeFirstZeroCentreParameterChartCoefficientMap (k := k) b)) :=
    Proj.awayι_toSpecCoeff Gₜ (MvPolynomial.X_mem_homogeneousSubmodule b) Nat.one_pos
  have hP₁ : (p.ker.comap ρ).comap U =
      Scheme.IdealSheafData.ofIdealTop ((J.map jf).map
        (Scheme.ΓSpecIso (CommRingCat.of (Hₜ b))).inv.hom) := by
    rw [← Scheme.IdealSheafData.comap_comp,hρ,Scheme.IdealSheafData.comap_comp,hP b]
    exact Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv
      (CommRingCat.ofHom jf) J
  have hP₂ : ((Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k)))).ker.comap (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ (Polynomial k)))).comap U =
      Scheme.IdealSheafData.ofIdealTop
        ((Ideal.span {nativeFirstZeroCentreParameterChartValue (k := k) b}).map
          (Scheme.ΓSpecIso (CommRingCat.of (Hₜ b))).inv.hom) := by
    rw [← Scheme.IdealSheafData.comap_comp,hβ,zero_parameter_kernel.{max u w} k,
      Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv]
    simp only [Ideal.map_span, Set.image_singleton, nativeFirstZeroCentreParameterChartValue,
      CommRingCat.hom_ofHom]
  change (p.ker.comap ρ ⊔ (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k)))).ker.comap (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule σ (Polynomial k)))).comap U = _
  rw [Scheme.IdealSheafData.comap_sup,hP₁,hP₂,actual_native_first_zero_centre_chart_ideal]
  apply Scheme.IdealSheafData.ext_of_isAffine
  simp [Scheme.IdealSheafData.ideal_sup, Ideal.map_sup, J, jf]

end
end EPI.ActualNativeProjectiveZeroCentreChart
