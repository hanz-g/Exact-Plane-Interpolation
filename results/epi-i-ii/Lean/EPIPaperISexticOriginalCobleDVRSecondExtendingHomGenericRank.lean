import EPIPaperISexticOriginalCobleDVRSecondExtendingHomFractionBaseChange
import EPIPaperISexticOriginalCobleDVRSecondExtendingHomFinite
import EPIPowerSeriesFreeResidue
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.TensorProduct.Finite

/-! Dimension transfer for the same original native Hom: the dimension
of its genuine generic fibre agrees with the dimension of its actual
residue quotient. The latter injects into the actual W Hom.
Finite-dimensionality of the W Hom is still an explicit hypothesis. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry TensorProduct

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev R := PowerSeries K
private abbrev L := FractionRing (PowerSeries K)
private abbrev i := (originalCobleDVRSecondGenericOpen K v).ι
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K v d (d/6)
private abbrev H (d t : ℕ) := A K v t ⟶ B K v d
private abbrev G (d t : ℕ) := (A K v t).restrict (i K v) ⟶ (B K v d).restrict (i K v)
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K v) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K v)
private abbrev HW (d t : ℕ) := (AW K v).obj (A K v t) ⟶ (AW K v).obj (B K v d)

theorem originalCoble_extending_Hom_generic_finrank_le_actual_W (d t : ℕ)
    (hW : letI := originalCobleExtensionWHomModule K v d t
      FiniteDimensional K (HW K v d t)) :
    letI := originalCobleExtensionHomModule K v d t
    letI := originalCobleExtensionWHomModule K v d t
    letI := originalCobleExtendingGenericFractionModule K v d (d/6) t
    FiniteDimensional (L K) (G K v d t) ∧
      Module.finrank (L K) (G K v d t) =
        Module.finrank K (H K v d t ⧸ (originalCobleExtensionHomTauLinear K v d t).range) ∧
      Module.finrank (L K) (G K v d t) ≤ Module.finrank K (HW K v d t) := by
  let _ := originalCobleExtensionHomModule K v d t
  let _ := originalCobleExtensionWHomModule K v d t
  let _ := originalCobleExtendingGenericFractionModule K v d (d/6) t
  let _ := originalCobleExtendingHomDVRModule K v d (d/6) t
  let _ : FiniteDimensional K (HW K v d t) := hW
  have h := originalCoble_extending_Hom_finite_free_of_actual_W_finite K v d t hW
  let _ : Module.Finite (R K) (H K v d t) := h.1
  let _ : Module.Free (R K) (H K v d t) := h.2
  let E := originalCoble_extending_Hom_fractionBaseChange K v d (d/6) t
  have hGF : FiniteDimensional (L K) (G K v d t) :=
    Module.Finite.of_surjective E.toLinearMap E.surjective
  let T := originalCobleExtensionHomTauLinear K v d t
  have hG : Module.finrank (L K) (G K v d t) = Module.finrank (R K) (H K v d t) :=
    E.finrank_eq.symm.trans Module.finrank_baseChange
  have hQ : Module.finrank K (H K v d t ⧸ T.range) = Module.finrank (R K) (H K v d t) :=
    EPI.PowerSeriesFreeResidue.finrank_quotient_X_range_eq T
      (originalCoble_extending_Hom_const_scalar K v d t)
      (originalCoble_extending_Hom_X_scalar K v d t)
  have hQW : Module.finrank K (H K v d t ⧸ T.range) ≤ Module.finrank K (HW K v d t) :=
    LinearMap.finrank_le_finrank_of_injective
      (f := originalCobleExtensionHomWQuotientLinear K v d t)
      (originalCobleExtensionHomWQuotientLinear_injective K v d t)
  have hEq := hG.trans hQ.symm
  exact ⟨hGF,hEq,hEq.le.trans hQW⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
