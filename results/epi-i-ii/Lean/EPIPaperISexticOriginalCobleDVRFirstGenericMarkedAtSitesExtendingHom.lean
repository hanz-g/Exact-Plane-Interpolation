import EPIPaperISexticOriginalCobleDVRFirstGenericMarkedAtSitesSectionsOnDtau
import EPIPaperISexticOriginalCobleDVRFirstGenericMarkedSectionsHomIso

/-! Same literal original ten generic moving points and the actual
second extending generic Hom: the original degree-d equal-weight
atSites kernel injects linearly into the very native Hom bounded by
the central-fibre restriction. This step uses only actual coefficient
and module isomorphisms, not an abstract interpolation family. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules BiranII
open EPI.PolynomialJet
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev L := FractionRing (PowerSeries K)
private abbrev U := originalCobleDVRSecondGenericOpen K v
private abbrev A (t : ℕ) := (originalCobleDVRSecondExtendingSource K v t).restrict (U K v).ι
private abbrev B (d q : ℕ) := (originalCobleDVRSecondExtendingTarget K v d q).restrict (U K v).ι
private abbrev S (d m : ℕ) :=
  LinearMap.ker (BiranII.atSites (fun _ : Fin 10 => m) (originalCobleDVRGenericMarks K v) (d+1))

theorem original_coble_actual_generic_marked_atSites_injects_into_extending_Hom
    (d m t q : ℕ) (hm : m+t=2*q) :
    letI := originalCobleExtendingGenericFractionModule K v d q t
    ∃ e : S K v d m →ₗ[L K] (A K v t ⟶ B K v d q), Function.Injective e := by
  let _ := originalCobleExtendingGenericFractionModule K v d q t
  let _ := originalCobleFirstGenericMarkedSectionsModule K v d m
  let _ := originalCobleFirstGenericMarkedHomModule K v d q t
  obtain ⟨e₀⟩ := original_coble_actual_generic_marked_atSites_sections_on_Dtau K v d m
  obtain ⟨e₁⟩ := original_coble_first_actual_generic_marked_sections_Hom_linear_equiv K v d m t q hm
  obtain ⟨e₂,h₂⟩ := original_coble_actual_first_generic_Hom_injects_into_extending_generic K v d q t
  let e := e₀.trans e₁
  exact ⟨e₂.comp e.toLinearMap,h₂.comp e.injective⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
