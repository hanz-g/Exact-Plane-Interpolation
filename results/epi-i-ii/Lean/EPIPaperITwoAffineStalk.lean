import EPIPaperITwoBothForms

/-! Projective-line stalks are localizations of a single polynomial ring. -/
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

abbrev Aff (K : Type u) [Field K] := MvPolynomial (Fin 1) K

theorem affine_chart (y : Line K) :
    ∃ x : PrimeSpectrum (Aff K), (IsClosed {y} → x.asIdeal.IsMaximal) ∧
      Nonempty (↑((Line K).presheaf.stalk y) ≃+* Localization.AtPrime x.asIdeal) := by
  obtain ⟨i,z,rfl⟩ := (ProjCoordinates.cover K 1).exists_eq y
  change Fin 2 at i
  change SpecOf (MvPolynomial (Fin 1) K) at z
  let x : PrimeSpectrum (Aff K) := z
  let p : SpecOf (Aff K) ⟶ Line K := ProjCoordinates.inclusion K i
  have : IsOpenImmersion p := ProjCoordinates.open_inclusion K i
  refine ⟨x,?_,⟨(asIso ((ProjCoordinates.inclusion K i).stalkMap z)).commRingCatIsoToRingEquiv.trans
    (AlgebraicGeometry.Spec.stalkIso (.of (Aff K)) x).commRingCatIsoToRingEquiv⟩⟩
  intro h
  apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp
  have e : p ⁻¹' {p z} = {z} := Set.ext fun _ => p.injective.eq_iff
  change IsClosed ({z} : Set (SpecOf (Aff K)))
  rw [← e]
  exact h.preimage p.continuous

theorem LinearStalk.domain {R : Type u} [CommRing R] (s : LinearStalk K R) : IsDomain R := by
  obtain ⟨y,⟨e⟩⟩ := s
  obtain ⟨x,_,⟨g⟩⟩ := affine_chart y
  exact Function.Injective.isDomain (e.trans g) (e.trans g).injective

end
end EPI.Incidence.Coble.TwoBranches
