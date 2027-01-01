import EPI.SeamProjChart

/-! Exact inverse images of all other standard charts in the affine coordinates. -/
namespace EPI.Incidence.Coble.ProjCoordinates
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
variable {i k : Fin (n+1)}
theorem open_union (R : Type u) [CommRing R] (n : ℕ) :
    ⨆ i : Fin (n+1), (inclusion R i).opensRange = ⊤ := by
  simp only [inclusion_range]
  exact Proj.iSup_basicOpen_eq_top (graded R n) X (irrelevant_eq_span_X _ R).le

theorem covered (x : space R n) :
    ∃ i : Fin (n+1), ∃ y, inclusion R i y = x := by
  have h : x ∈ ⨆ i : Fin (n+1), (inclusion R i).opensRange := by
    rw [open_union]
    exact trivial
  simpa only [TopologicalSpace.Opens.iSup_mk,TopologicalSpace.Opens.mem_mk,
    Set.mem_iUnion] using! h

def cover (R : Type u) [CommRing R] (n : ℕ) : (space R n).OpenCover :=
  Scheme.Cover.mkOfCovers (Fin (n+1)) (fun _ => Copies.SpecOf (MvPolynomial (Fin n) R))
    (inclusion R) covered (fun _ => inferInstance)

theorem preimage (R : Type u) [CommRing R] (i k : Fin (n+1)) :
    inclusion R i ⁻¹ᵁ (inclusion R k).opensRange = PrimeSpectrum.basicOpen (coords R i k) := by
  rw [inclusion_range,inclusion,Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen _ (lin R i) _ (lin R k) one_pos,isLocalizationElem_X]
  ext x
  change affineRead R i (awayXRatio i k) ∉ x.asIdeal ↔ _
  rw [read_ratio]
  rfl

end
end EPI.Incidence.Coble.ProjCoordinates
