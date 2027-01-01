import EPIPaperISexticOriginalCobleDVRSecondWLocalEulerOpens

/-! The native g-chart lies in the actual finite Euler coordinate open,
from the already strict true local projection preimage and ordered
native binary chart arrow. No separate containment hypothesis. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev n (U : (Y K v).affineOpens) := originalCobleDVRSecondNativeExceptionalToGlobalW K v U
private abbrev p := originalCobleDVRSecondGlobalWToGamma K v
private abbrev j (U : (Y K v).affineOpens) := originalCobleDVRSecondCenterAffineChart K v U
private abbrev hW (U : (Y K v).affineOpens) :=
  originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K v U
private abbrev a (U : (Y K v).affineOpens) (s : actualReesIndex (I K v U)) :=
  nativeExceptionalFibreChart (I K v U) s ≫ (hW K v U).isoPullback.hom


private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev V (A : Type u) [CommRing A] (i : Fin 2) :=
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) A) (MvPolynomial.X i)

theorem original_Coble_W_native_g_chart_in_finite_Euler_open
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s) (δ : D K v U) :
    ⊤ ≤ (a K v U s ≫ originalCobleDVRSecondW_localEulerProjection K v U t s R δ) ⁻¹ᵁ V K 0 := by
  let l := originalCobleDVRSecondW_localEulerProjection K v U t s R δ
  let c := standardBinaryChartArrow (D K v U) 1
  let b := (exceptionalBinaryChartIso R.e₁ R.u₁).hom
  have he : a K v U s ≫ R.E.hom = b ≫ c :=
    (Category.assoc _ _ _).trans R.right_eq
  have hpre : l ⁻¹ᵁ V K 0 = R.E.hom ⁻¹ᵁ V (D K v U) 1 :=
    (originalCobleDVRSecondW_localEulerProjection_coordinate_preimages K v U t s R δ).1
  rw [Scheme.Hom.comp_preimage,hpre,← Scheme.Hom.comp_preimage,he,
    Scheme.Hom.comp_preimage]
  have hr : c.opensRange = V (D K v U) 1 :=
    Proj.opensRange_awayι _ _ (standardBinaryVar_mem (D K v U) 1) (by decide : 0 < (1 : ℕ))
  rw [← hr]
  exact b.preimage_top.ge.trans (b.preimage_mono (by intro x _; exact ⟨x,rfl⟩))

end EPIPaperISexticProj.E0AlgebraicSpecialization
