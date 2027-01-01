import BiranIISelectedNativeReesArmIntegral

/-! On each original selected affine containing the point in the base cover,
the actual centre ideal is nonzero in its integral coefficient domain.
This is the precise input for principal framed refinements. -/
namespace BiranII.SelectedNonzeroAffineCenter
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_selected_nonzero_affine_center
    {Y : Scheme.{u}} [IsIntegral Y] (D : Y.IdealSheafData)
    (hW : (D.support.compl : Set ↥Y).Nonempty)
    {R : Type u} [CommRing R] (J : Ideal R)
    (j : Spec (CommRingCat.of R) ⟶ Y) [IsOpenImmersion j]
    (x : Spec (CommRingCat.of R))
    (hJ : D.comap j = Scheme.IdealSheafData.ofIdealTop
      (J.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)) :
    IsDomain R ∧ ∃ a : R, a ∈ J ∧ a ≠ 0 := by
  let _ : Nonempty ↥(Spec (CommRingCat.of R)) := ⟨x⟩
  let _ : IsIntegral (Spec (CommRingCat.of R)) := isIntegral_of_isOpenImmersion j
  let _ : IsDomain R := (affine_isIntegral_iff (CommRingCat.of R)).mp inferInstance
  have hDen : Dense (D.support.compl : Set ↥Y) := D.support.compl.isOpen.dense hW
  obtain ⟨w,hwW,hwU⟩ := hDen.exists_mem_open j.opensRange.isOpen
    ⟨j x, Scheme.Hom.mem_opensRange.mpr ⟨x,rfl⟩⟩
  obtain ⟨v,rfl⟩ := Scheme.Hom.mem_opensRange.mp hwU
  have hSupp : Set.preimage j (D.support : Set ↥Y) = PrimeSpectrum.zeroLocus (J : Set R) := by
    have hs : ((D.comap j).support : Set ↥(Spec (CommRingCat.of R))) =
        Set.preimage j (D.support : Set ↥Y) := by
      rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage]
    have hc := congrArg (fun I' : (Spec (CommRingCat.of R)).IdealSheafData =>
      (I'.support : Set ↥(Spec (CommRingCat.of R)))) hJ
    exact hs.symm.trans (hc.trans (BiranII.SelectedNativeReesArmIntegral.coefficient_center_support J))
  have hv : v ∉ PrimeSpectrum.zeroLocus (J : Set R) := by
    rw [← hSupp]
    exact hwW
  obtain ⟨a,ha,hav⟩ := Set.not_subset.mp (fun h => hv
    ((PrimeSpectrum.mem_zeroLocus v (J : Set R)).mpr h))
  exact ⟨inferInstance,a,ha,fun hz => hav (hz ▸ v.asIdeal.zero_mem)⟩

end
end BiranII.SelectedNonzeroAffineCenter
