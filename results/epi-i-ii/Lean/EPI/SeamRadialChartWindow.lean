import EPI.SeamRadialChartPolynomial

/-! The previously chosen separating polynomial, with the radial substitution, cuts out exactly the required subchart. -/
namespace EPI.Incidence.Coble.RadialChart
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.ReesChange
open TauCeti.AlgebraicGeometry
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
variable {i k : Fin 2} {j l : Ten}
variable (L : ProjectiveMarks.Window W j) (i : Fin 2)
def filterPoly : Polys R := radial (W j) i L.mask

abbrev RingOf := Localization.Away (filterPoly L i)

def restrictRing : Polys R →+* RingOf L i := algebraMap _ _

def within : SpecOf (RingOf L i) ⟶ SpecOf (Polys R) :=
  Spec.map (CommRingCat.ofHom (restrictRing L i))

instance within_open : IsOpenImmersion (within L i) := by
  unfold within restrictRing RingOf
  infer_instance

theorem within_range : (within L i).opensRange = PrimeSpectrum.basicOpen (filterPoly L i) :=
  Scheme.Hom.opensRange_localizationAway (R:=CommRingCat.of (Polys R)) _

theorem window_test (x : SpecOf (Polys R)) :
    chart R i x ∈ Set.range (compare L) ↔ x ∈ Set.range (within L i) := by
  rw [compare_range,← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,chart_move,range_basic]
  change _ ↔ x ∈ (within L i).opensRange
  rw [within_range]
  rfl

theorem window_preimage : chart R i ⁻¹ᵁ (compare L).opensRange = (within L i).opensRange := by
  ext x
  exact window_test L i x

theorem window_subset :
    Set.range (within L i ≫ chart R i) ⊆ Set.range (compare L) := by
  rintro _ ⟨x,rfl⟩
  exact (window_test L i _).mpr (Set.mem_range_self _)

end
end EPI.Incidence.Coble.RadialChart
