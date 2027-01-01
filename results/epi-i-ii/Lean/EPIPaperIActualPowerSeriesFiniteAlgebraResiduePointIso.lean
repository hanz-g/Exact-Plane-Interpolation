import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.TensorProduct.Quotient

/-! The actual affine residue-point comparison for a finite algebra over the power series trait. A genuine pushout with the residue map and a point as its output forces the image to be the entire finite algebra by Nakayama. Injectivity on the original trait then makes the original arrow an isomorphism. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits TensorProduct
open scoped TensorProduct
universe u
variable {K : Type u} [Field K]

theorem actual_powerSeries_finite_algebra_residue_point_iso
    {A : CommRingCat.{u}} (φ : CommRingCat.of (PowerSeries K) ⟶ A)
    (ψ : A ⟶ CommRingCat.of K)
    (H : IsPushout (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K))) φ (𝟙 _) ψ)
    (hfin : φ.hom.Finite) (hinj : Function.Injective φ) : IsIso φ := by
  let R := PowerSeries K
  let : Algebra R A := φ.hom.toAlgebra
  let : Algebra R K := (PowerSeries.constantCoeff (R:=K)).toAlgebra
  have hf : RingHom.Finite (algebraMap R A) := hfin
  have : Module.Finite R A := RingHom.finite_algebraMap.mp hf
  let H₁ := CommRingCat.isPushout_tensorProduct R K A
  have H₂ : IsPushout (CommRingCat.ofHom (algebraMap R K)) (CommRingCat.ofHom (algebraMap R A))
      (𝟙 (CommRingCat.of K)) ψ := H
  let e := (H₁.isoIsPushout _ _ H₂).commRingCatIsoToRingEquiv
  have hR (a : A) : e ((Algebra.TensorProduct.includeRight (R:=R) (A:=K) (B:=A)) a) = ψ a :=
    ConcreteCategory.congr_hom (H₁.inr_isoIsPushout_hom _ _ H₂) a
  have hsurj : Function.Surjective (algebraMap R K) := PowerSeries.constantCoeff_surj
  have hKer₀ := Algebra.TensorProduct.ker_includeRight_of_surjective (R:=R) (T:=A) hsurj
  have hmax : RingHom.ker (algebraMap R K) = IsLocalRing.maximalIdeal R :=
    PowerSeries.ker_coeff_eq_max_ideal
  rw [hmax] at hKer₀
  have hKer : RingHom.ker ψ.hom = (IsLocalRing.maximalIdeal R).map (algebraMap R A) := by
    ext a
    rw [RingHom.mem_ker,← hKer₀,RingHom.mem_ker,← hR,map_eq_zero_iff e e.injective]
    rfl
  have hcomp (r : R) : ψ (φ r) = (PowerSeries.constantCoeff (R:=K)) r := by
    have h := ConcreteCategory.congr_hom H.w r
    exact (show (PowerSeries.constantCoeff (R:=K)) r = ψ (φ r) from h).symm
  let N := LinearMap.range (Algebra.linearMap R A)
  have hN : (⊤ : Submodule R A) ≤ N ⊔ IsLocalRing.maximalIdeal R • ⊤ := by
    intro a _
    obtain ⟨r,hr⟩ := hsurj (ψ a)
    have hr' : (PowerSeries.constantCoeff (R:=K)) r = ψ a := hr
    have hz : ψ (a - φ r) = 0 := by rw [map_sub,hcomp,hr',sub_self]
    have hmem : a - φ r ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R A) := by
      rw [Ideal.smul_top_eq_map,Submodule.restrictScalars_mem,← hKer]
      exact hz
    exact Submodule.mem_sup.mpr ⟨φ r,⟨r,rfl⟩,a-φ r,hmem,
      by abel⟩
  have hNtop : N = ⊤ := top_unique
    (Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
      (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge hN)
  have hs := LinearMap.range_eq_top.mp hNtop
  exact (ConcreteCategory.isIso_iff_bijective φ).mpr ⟨hinj,hs⟩

end
end EPI.Incidence.Coble.ActualSecondGeometry
