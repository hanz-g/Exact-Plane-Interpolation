import EPIPaperISexticOriginalCobleDVRProjectiveMarks

/-! The actual ambient projective coefficient cut for the one-parameter
Coble family. This constructs the genuine old plane arrow and its native
standard-open readback, not the first family's special-fibre isomorphism. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme (planeX₀ originalOpen)
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
local notation "Dvr" => PowerSeries K
local notation "G" => originalCobleDVRPlaneGrading K
local notation "G₀" => EPIPaperI.ActualPlaneChartZero.grade K
local notation "ρ" => (PowerSeries.constantCoeff : Dvr →+* K)

def originalCobleDVRPlaneGradedCut : G →+*ᵍ G₀ :=
  { MvPolynomial.map (σ := Fin 3) ρ with
    map_mem := by
      intro d p hp
      exact (MvPolynomial.mem_homogeneousSubmodule d _).2
        (((MvPolynomial.mem_homogeneousSubmodule d _).1 hp).map ρ) }

private theorem originalCobleDVRPlaneGradedCut_surjective :
    Function.Surjective (originalCobleDVRPlaneGradedCut K) :=
  MvPolynomial.map_surjective (σ := Fin 3) ρ PowerSeries.constantCoeff_surj

private theorem originalCobleDVRPlaneGradedCut_irrelevant :
    HomogeneousIdeal.irrelevant G₀ ≤
      (HomogeneousIdeal.irrelevant G).map (originalCobleDVRPlaneGradedCut K) :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective (originalCobleDVRPlaneGradedCut K)
    (originalCobleDVRPlaneGradedCut_surjective K)

def originalCobleDVRPlaneCut :
    EPIPaperI.ActualPlaneChartZero.NativeScheme.originalPlane K ⟶ originalCobleDVRPlane K :=
  Proj.map (originalCobleDVRPlaneGradedCut K) (originalCobleDVRPlaneGradedCut_irrelevant K)

private theorem originalCobleDVRPlaneGradedCut_zero_coeff :
    (originalCobleDVRPlaneGradedCut K).gradedZeroRingHom.comp (algebraMap Dvr (G 0)) =
      (algebraMap K (G₀ 0)).comp ρ := by
  apply RingHom.ext
  intro z
  apply Subtype.ext
  change originalCobleDVRPlaneGradedCut K
      (↑(algebraMap Dvr (G 0) z) : MvPolynomial (Fin 3) Dvr) =
    (↑(algebraMap K (G₀ 0) (ρ z)) : MvPolynomial (Fin 3) K)
  have hRel : (↑(algebraMap Dvr (G 0) z) : MvPolynomial (Fin 3) Dvr) = MvPolynomial.C z :=
    SetLike.GradeZero.coe_algebraMap G z
  have hOld : (↑(algebraMap K (G₀ 0) (ρ z)) : MvPolynomial (Fin 3) K) =
      MvPolynomial.C (ρ z) :=
    SetLike.GradeZero.coe_algebraMap G₀ (ρ z)
  exact (congrArg (fun f : MvPolynomial (Fin 3) Dvr => originalCobleDVRPlaneGradedCut K f)
    hRel).trans ((MvPolynomial.map_C ρ z).trans hOld.symm)

theorem originalCobleDVRPlaneCut_over_base :
    originalCobleDVRPlaneCut K ≫ Proj.toSpecCoeff (R := Dvr) G =
      Proj.toSpecCoeff (R := K) G₀ ≫ Spec.map (CommRingCat.ofHom ρ) := by
  simp only [originalCobleDVRPlaneCut, Proj.toSpecCoeff_def, Category.assoc,
    Proj.map_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    originalCobleDVRPlaneGradedCut_zero_coeff K]

theorem originalCobleDVRPlaneCut_preimage_X₀ :
    originalCobleDVRPlaneCut K ⁻¹ᵁ originalCobleDVRPlane_X₀Open K = originalOpen K := by
  have hX : originalCobleDVRPlaneGradedCut K (originalCobleDVRPlane_X₀ K) = planeX₀ K :=
    MvPolynomial.map_X ρ (0 : Fin 3)
  exact (Proj.map_preimage_basicOpen (originalCobleDVRPlaneGradedCut K)
    (originalCobleDVRPlaneGradedCut_irrelevant K) (originalCobleDVRPlane_X₀ K)).trans
      (congrArg (Proj.basicOpen G₀) hX)

end EPIPaperISexticProj.E0AlgebraicSpecialization
