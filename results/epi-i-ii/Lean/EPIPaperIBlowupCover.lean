import EPIPaperIBlowupRatios
import TauCeti.AlgebraicGeometry.Blowup.AffineCharts

/-! Instantiate the two standard opens of the actual Proj of the Rees algebra. -/
namespace EPI.Incidence.Coble.ModifiedChart
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open Polynomial
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {m : ℕ} {S : Expansion K m} {i : Face}
variable {A : Type u} [CommRing A] {x y : A} {I : Ideal A}

abbrev chartOpen (hx : x ∈ I) := affineBlowupι (Localization.Away x) hx

theorem pair_cover (e : pairIdeal x y = I) (hx : x ∈ I) (hy : y ∈ I) :
    (chartOpen hx).opensRange ⊔ (chartOpen hy).opensRange = ⊤ := by
  subst I
  simp only [chartOpen,opensRange_affineBlowupι]
  exact sup_basicOpen_monomialDegreeOne_span_pair x y

theorem first_mem (e : pairIdeal x y = I) : x ∈ I := by
  rw [← e,pairIdeal]
  exact Ideal.subset_span (Set.mem_insert _ _)

abbrev surfaceOpen (S : Expansion K m) (i : Face) :=
  chartOpen (first_mem (turn S i))
abbrev curveOpen (S : Expansion K m) (i : Face) :=
  chartOpen (first_mem (on_curve_centre S i))

theorem ambient_cover (S : Expansion K m) :
    (surfaceOpen S .old).opensRange ⊔ (surfaceOpen S .bridge).opensRange = ⊤ :=
  pair_cover (turn S .old) _ _

theorem curve_cover (S : Expansion K m) :
    (curveOpen S .old).opensRange ⊔ (curveOpen S .bridge).opensRange = ⊤ :=
  pair_cover (on_curve_centre S .old) _ _

theorem native_overlap (hx : x ∈ I) (hy : y ∈ I) :
    chartOpen hx ⁻¹ᵁ (chartOpen hy).opensRange =
      (PrimeSpectrum.basicOpen (rawRatio I x hy) : (Spec (.of (Native I x))).Opens) := by
  simp only [chartOpen,opensRange_affineBlowupι,affineBlowupι_preimage_basicOpen]
  rfl

end
end EPI.Incidence.Coble.ModifiedChart
