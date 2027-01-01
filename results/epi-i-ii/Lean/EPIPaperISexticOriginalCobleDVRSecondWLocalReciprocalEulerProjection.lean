import EPIPaperISexticOriginalCobleDVRSecondWAxisEulerProjection
import EPIPaperICobleStandardBinaryAffineNormalizeIdentity
import EPIPaperICobleStandardBinaryReciprocalEulerChartRatio

/-! The literal reciprocal Euler projection with normalizer (1,0)
is the same original local ordered native binary projection followed
by the true infinity shear and scalar projection, and the real g∞
chart is contained in its X₁ chart. No independent global p_z. -/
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
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev j := originalCobleDVRSecondCenterAffineChart K v
private abbrev p := originalCobleDVRSecondGlobalWToGamma K v
private abbrev W₀ (U : (Y K v).affineOpens) :=
  (originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K v U).isoPullback.hom
private abbrev A (U : (Y K v).affineOpens) (s : actualReesIndex (I K v U)) :=
  nativeExceptionalFibreChart (I K v U) s ≫ W₀ K v U
private abbrev G (R : Type u) [CommRing R] := MvPolynomial.homogeneousSubmodule (Fin 2) R
private abbrev V (R : Type u) [CommRing R] (i : Fin 2) := Proj.basicOpen (G R) (MvPolynomial.X i)

def originalCobleDVRSecondW_localReciprocalEulerProjection
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s) (δ : D K v U) :
    pullback (j K v U) (p K v) ⟶ standardBinaryProj K :=
  let _ : Algebra K (D K v U) := (originalCobleDVRSecondCentreActualKRing K v U).toAlgebra
  R.E.hom ≫ (standardBinaryEulerInfinityChangeIso (D K v U) δ).hom ≫ standardBinaryScalarProjection K (D K v U)

theorem original_Coble_W_reciprocal_axis_projection_is_local_one_zero
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s) (δ : D K v U) :
    originalCobleDVRSecondW_axisEulerProjection K v U t s R 1 0 δ true =
      originalCobleDVRSecondW_localReciprocalEulerProjection K v U t s R δ := by
  let _ : Algebra K (D K v U) := (originalCobleDVRSecondCentreActualKRing K v U).toAlgebra
  let N := (standardBinaryAffineNormalizeIso (D K v U) (1 : (D K v U)ˣ) 0).hom
  let E := (standardBinaryEulerInfinityChangeIso (D K v U) δ).hom
  let S := standardBinaryScalarProjection K (D K v U)
  change (R.E.hom ≫ N ≫ E) ≫ S = R.E.hom ≫ E ≫ S
  have hN : N = 𝟙 (standardBinaryProj (D K v U)) :=
    standardBinaryAffineNormalizeIso_one_zero (D K v U)
  calc
    _ = (R.E.hom ≫ E) ≫ S := by rw [hN, Category.id_comp]
    _ = _ := Category.assoc _ _ _

theorem original_Coble_W_native_gInfinity_chart_in_reciprocal_Euler_open
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s) (δ : D K v U) :
    ⊤ ≤ (A K v U s ≫ originalCobleDVRSecondW_localReciprocalEulerProjection K v U t s R δ) ⁻¹ᵁ V K 1 := by
  let _ : Algebra K (D K v U) := (originalCobleDVRSecondCentreActualKRing K v U).toAlgebra
  let F := (standardBinaryEulerInfinityChangeIso (D K v U) δ).hom ≫ standardBinaryScalarProjection K (D K v U)
  let a := A K v U s
  let c := standardBinaryChartArrow (D K v U) 1
  let b := (exceptionalBinaryChartIso R.e₁ R.u₁).hom
  have hE : a ≫ R.E.hom = b ≫ c := (Category.assoc _ _ _).trans R.right_eq
  have hh : a ≫ originalCobleDVRSecondW_localReciprocalEulerProjection K v U t s R δ = (b ≫ c) ≫ F := by
    change a ≫ R.E.hom ≫ F = _
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun z => z ≫ F) hE)
  have hF : F ⁻¹ᵁ V K 1 = V (D K v U) 1 := by
    change ((standardBinaryEulerInfinityChangeIso (D K v U) δ).hom ≫
      standardBinaryScalarProjection K (D K v U)) ⁻¹ᵁ V K 1 = _
    rw [Scheme.Hom.comp_preimage,standardBinaryScalarProjection_preimage_coordinate]
    exact (standardBinaryEulerInfinityChangeIso_preimage (D K v U) δ).2
  rw [hh,Scheme.Hom.comp_preimage,hF,Scheme.Hom.comp_preimage]
  have hr : c.opensRange = V (D K v U) 1 :=
    Proj.opensRange_awayι _ _ (standardBinaryVar_mem (D K v U) 1) (by decide : 0 < (1 : ℕ))
  rw [← hr]
  exact b.preimage_top.ge.trans (b.preimage_mono (by intro x _; exact ⟨x,rfl⟩))

end EPIPaperISexticProj.E0AlgebraicSpecialization
