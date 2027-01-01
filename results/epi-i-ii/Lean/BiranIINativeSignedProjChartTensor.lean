/- Thin local multiplication from pinned TauCeti ProjectiveSpectrum
TwistingSheaf/LocalTriviality and TensorProduct (Apache-2.0). The proof uses
epiThinChartGenerator and multiplication on basic opens. -/
import EPIThinProjTwistLocalFrame

namespace AlgebraicGeometry.Proj.twistingSheaf
open CategoryTheory HomogeneousLocalization TensorProduct
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable {𝒜 : ℕ → σ} [GradedRing 𝒜]

theorem actual_epi_thin_chart_generators_mul (m n : ℤ)
    {f : A} (hf : f ∈ 𝒜 1) {U : (Proj 𝒜).Opens} (hU : U ≤ basicOpen 𝒜 f) :
    mul 𝒜 U m n (epiThinChartGenerator m f hf U hU) (epiThinChartGenerator n f hf U hU) =
      epiThinChartGenerator (m + n) f hf U hU := by
  apply ext
  intro x
  let := x.val.isPrime
  simp only [mul_apply,epiThinChartGenerator_apply,Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  change f ^ (-(m+n)).toNat * (f ^ m.toNat * f ^ n.toNat) =
    (f ^ (-m).toNat * f ^ (-n).toNat) * f ^ (m+n).toNat
  simp only [← pow_add]
  congr 1
  omega

def nativeSignedChartTensorEquiv (m n : ℤ) {f : A}
    (hf : f ∈ 𝒜 1) {U : (Proj 𝒜).Opens} (hU : U ≤ basicOpen 𝒜 f) :
    Γ(twistingSheaf 𝒜 m,U) ⊗[Γ(Proj 𝒜,U)] Γ(twistingSheaf 𝒜 n,U) ≃ₗ[Γ(Proj 𝒜,U)]
      Γ(twistingSheaf 𝒜 (m+n),U) :=
  TensorProduct.congr (epiThinChartSectionsLinearEquiv m f hf U hU).symm
      (epiThinChartSectionsLinearEquiv n f hf U hU).symm ≪≫ₗ
    TensorProduct.lid Γ(Proj 𝒜,U) Γ(Proj 𝒜,U) ≪≫ₗ
      epiThinChartSectionsLinearEquiv (m+n) f hf U hU

theorem actual_native_signed_chart_tensor_equiv_tmul (m n : ℤ) {f : A}
    (hf : f ∈ 𝒜 1) {U : (Proj 𝒜).Opens} (hU : U ≤ basicOpen 𝒜 f)
    (s : Γ(twistingSheaf 𝒜 m,U)) (t : Γ(twistingSheaf 𝒜 n,U)) :
    nativeSignedChartTensorEquiv m n hf hU (s ⊗ₜ t) = mul 𝒜 U m n s t := by
  let a := (epiThinChartSectionsLinearEquiv m f hf U hU).symm s
  let b := (epiThinChartSectionsLinearEquiv n f hf U hU).symm t
  have hs : s = a • epiThinChartGenerator m f hf U hU :=
    ((epiThinChartSectionsLinearEquiv m f hf U hU).apply_symm_apply s).symm
  have ht : t = b • epiThinChartGenerator n f hf U hU :=
    ((epiThinChartSectionsLinearEquiv n f hf U hU).apply_symm_apply t).symm
  calc
    nativeSignedChartTensorEquiv m n hf hU (s ⊗ₜ t) =
        (a*b) • epiThinChartGenerator (m+n) f hf U hU := by
      simp only [nativeSignedChartTensorEquiv,LinearEquiv.trans_apply,TensorProduct.congr_tmul,
        TensorProduct.lid_tmul,smul_eq_mul]
      rfl
    _ = mul 𝒜 U m n s t := by
      rw [hs,ht,LinearMap.map_smul₂,LinearMap.map_smul,actual_epi_thin_chart_generators_mul,mul_smul]

theorem actual_native_signed_chart_tensor_lift_bijective (m n : ℤ) {f : A}
    (hf : f ∈ 𝒜 1) {U : (Proj 𝒜).Opens} (hU : U ≤ basicOpen 𝒜 f) :
    Function.Bijective (TensorProduct.lift (mul 𝒜 U m n)) := by
  have h : TensorProduct.lift (mul 𝒜 U m n) =
      (nativeSignedChartTensorEquiv m n hf hU).toLinearMap :=
    TensorProduct.ext' fun s t => (actual_native_signed_chart_tensor_equiv_tmul m n hf hU s t).symm
  rw [h]
  exact (nativeSignedChartTensorEquiv m n hf hU).bijective

end
end AlgebraicGeometry.Proj.twistingSheaf
