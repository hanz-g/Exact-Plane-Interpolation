import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! Select a principal refinement of the literal selected marked affine
inside a chosen frame of the actual outer projective factor. Every given
base point is kept. No global change of projective coordinates is required. -/
namespace BiranII.SelectedMarkedPrincipalFrame
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_choose_marked_principal_frame
    {Y P : Scheme.{u}} {A : Type u} [CommRing A]
    (j : Spec (CommRingCat.of A) ⟶ Y) (v : Y ⟶ P)
    {ι : Type w} (Q : ι → P.Opens) (hQ : (⨆ i, Q i) = ⊤)
    (x : Spec (CommRingCat.of A)) :
    ∃ (i : ι) (g : A), x ∈ PrimeSpectrum.basicOpen g ∧ g ≠ 0 ∧
      PrimeSpectrum.basicOpen g ≤ (j ≫ v) ⁻¹ᵁ Q i := by
  have hx : (j ≫ v) x ∈ (⨆ i, Q i) := hQ.symm ▸ Opens.mem_top _
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
  have hi' : x ∈ (j ≫ v) ⁻¹ᵁ Q i := hi
  obtain ⟨_,⟨g,rfl⟩,hg,hgQ⟩ :=
    (Opens.isBasis_iff_nbhd.mp (PrimeSpectrum.isBasis_basic_opens (R := A))) hi'
  have hg₀ : g ≠ 0 := fun h =>
    (PrimeSpectrum.mem_basicOpen g x).mp hg (h ▸ x.asIdeal.zero_mem)
  exact ⟨i,g,hg,hg₀,hgQ⟩

end
end BiranII.SelectedMarkedPrincipalFrame
