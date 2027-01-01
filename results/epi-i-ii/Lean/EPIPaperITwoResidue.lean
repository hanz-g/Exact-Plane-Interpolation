import EPIPaperITwoPresentation

/-! The scheme-theoretic local ring of an individual marked intersection is the ground field. -/
namespace EPI.Incidence.Coble.TwoBranches
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {n : ℕ}
variable {X Y Z U : Scheme.{u}}
variable {I J : X.IdealSheafData} {x : X}

def field_stalk (x : SpecOf K) : (SpecOf K).presheaf.stalk x ≃+* K := by
  let y : PrimeSpectrum K := x
  let H : y.asIdeal.primeCompl ≤ IsUnit.submonoid K := by
    intro a ha
    exact isUnit_iff_ne_zero.mpr (fun h => ha (h.symm ▸ y.asIdeal.zero_mem))
  exact (AlgebraicGeometry.Spec.stalkIso (.of K) x).commRingCatIsoToRingEquiv.trans
    (IsLocalization.atUnits K _ (S:=Localization.AtPrime y.asIdeal) H).symm.toRingEquiv

theorem field_point (p : SpecOf K ⟶ X) [IsClosedImmersion p] (h : x ∈ Set.range p) :
    Model p.ker x K := by
  obtain ⟨z,rfl⟩ := h
  exact (branch p z).trans (field_stalk z)

end
end EPI.Incidence.Coble.TwoBranches
