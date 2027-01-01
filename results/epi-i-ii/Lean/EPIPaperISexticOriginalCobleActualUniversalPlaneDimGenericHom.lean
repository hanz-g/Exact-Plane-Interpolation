import EPISharedUniversalAtSitesGenericSpecialization
import EPIPaperISexticOriginalCobleDVRFirstGenericMarkedAtSitesExtendingHom

/-! Exact universal generic plane system dimension comparison
with the SAME original marked Coble DVR generic extending Hom.
It factors the native original atSites injection and universal
maximal-rank specialization, independently of the W rank bound. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenDualFrame EPIShared.ActualAtSitesMatrix BiranII
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev L := FractionRing (PowerSeries K)
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K v d (d/6)
private abbrev j := (originalCobleDVRSecondGenericOpen K v).ι
private abbrev G (d t : ℕ) := (A K v t).restrict (j K v) ⟶ (B K v d).restrict (j K v)

theorem original_coble_universal_planeDim_le_actual_generic_Hom
    (d m t : ℕ) (hm : m+t=2*(d/6))
    (hFin : letI := originalCobleExtendingGenericFractionModule K v d (d/6) t
      FiniteDimensional (L K) (G K v d t)) :
    letI := originalCobleExtendingGenericFractionModule K v d (d/6) t
    planeDim (fun _ : Fin 10 => m) (universalGenericMarks K (ι := Fin 10)) (d+1) ≤
      Module.finrank (L K) (G K v d t) := by
  let _ := originalCobleExtendingGenericFractionModule K v d (d/6) t
  let _ : FiniteDimensional (L K) (G K v d t) := hFin
  let a : K →+* L K := (algebraMap (PowerSeries K) (L K)).comp PowerSeries.C
  have hUniversal := planeDim_universal_generic_le_field_extension K a
    (originalCobleDVRGenericMarks K v) (fun _ : Fin 10 => m) (d+1)
  obtain ⟨e,he⟩ := original_coble_actual_generic_marked_atSites_injects_into_extending_Hom
    K v d m t (d/6) hm
  exact hUniversal.trans (LinearMap.finrank_le_finrank_of_injective (f := e) he)

end EPIPaperISexticProj.E0AlgebraicSpecialization
