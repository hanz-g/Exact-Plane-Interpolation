import BiranIINativeNonzeroReesOffCenter
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! The chosen nonempty marked arm is the same actual affine Rees chart.
Integral base and an existing nonempty off-center reference open force the
literal center ideal on this affine to be nonzero. This gives an actual
point in the overlap, not a point chosen in a replacement model. -/
namespace BiranII.SelectedNativeReesArmIntegral
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

open BiranII.NativeNonzeroReesOffCenter

theorem coefficient_center_support {R : Type u} [CommRing R] (J : Ideal R) :
    ((Scheme.IdealSheafData.ofIdealTop
      (J.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).support :
      Set ↥(Spec (CommRingCat.of R))) = PrimeSpectrum.zeroLocus (J : Set R) := by
  rw [Scheme.IdealSheafData.coe_support_ofIdealTop,
    Ideal.map_eq_image_of_surjective _ (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv).2]
  exact Spec_zeroLocus_eq_zeroLocus (R := CommRingCat.of R) (J : Set R)

theorem actual_native_rees_arm_integral_and_meets_off_center
    {X Y P : Scheme.{u}} [IsIntegral Y] (b : X ⟶ Y)
    (D : Y.IdealSheafData) (hW : (D.support.compl : Set ↥Y).Nonempty)
    {R : Type u} [CommRing R] (J : Ideal R)
    (j : Spec (CommRingCat.of R) ⟶ Y) [IsOpenImmersion j] (l : P ⟶ X)
    (e : P ≅ Proj (reesAlgebra.grade J))
    (hOver : l ≫ b = e.hom ≫ Proj.toSpecCoeff (reesAlgebra.grade J) ≫ j)
    (hJ : D.comap j = Scheme.IdealSheafData.ofIdealTop
      (J.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom))
    (hp : Nonempty P) :
    IsIntegral P ∧ ∃ z : P, b (l z) ∈ D.support.compl := by
  let p := Proj.toSpecCoeff (reesAlgebra.grade J)
  obtain ⟨z⟩ := hp
  let z₀ := p (e.hom z)
  let _ : Nonempty ↥(Spec (CommRingCat.of R)) := ⟨z₀⟩
  let _ : IsIntegral (Spec (CommRingCat.of R)) := isIntegral_of_isOpenImmersion j
  let _ : IsDomain R := (affine_isIntegral_iff (CommRingCat.of R)).mp inferInstance
  have hDen : Dense (D.support.compl : Set ↥Y) := D.support.compl.isOpen.dense hW
  obtain ⟨w,hwW,hwU⟩ := hDen.exists_mem_open j.opensRange.isOpen
    ⟨j z₀,Scheme.Hom.mem_opensRange.mpr ⟨z₀,rfl⟩⟩
  obtain ⟨v,rfl⟩ := Scheme.Hom.mem_opensRange.mp hwU
  have hSupp : Set.preimage j (D.support : Set ↥Y) = PrimeSpectrum.zeroLocus (J : Set R) := by
    have hs : ((D.comap j).support : Set ↥(Spec (CommRingCat.of R))) =
        Set.preimage j (D.support : Set ↥Y) := by
      rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage]
    have hc := congrArg (fun I' : (Spec (CommRingCat.of R)).IdealSheafData =>
      (I'.support : Set ↥(Spec (CommRingCat.of R)))) hJ
    exact hs.symm.trans (hc.trans (coefficient_center_support J))
  have hv : v ∉ PrimeSpectrum.zeroLocus (J : Set R) := by
    rw [← hSupp]
    exact hwW
  obtain ⟨a,ha,hav⟩ := Set.not_subset.mp (fun h => hv ((PrimeSpectrum.mem_zeroLocus v (J : Set R)).mpr h))
  have ha0 : a ≠ 0 := fun hz => hav (hz ▸ v.asIdeal.zero_mem)
  obtain ⟨x,hx⟩ := actual_nonzero_rees_proj_has_point_over_coefficient_basicOpen J a ha ha0
  let _ : IsIntegral (Proj (reesAlgebra.grade J)) := actual_nonzero_native_rees_proj_integral J a ha ha0
  refine ⟨IsIntegral.of_isIso e.inv,e.inv x,?_⟩
  have hxW : j (p x) ∈ D.support.compl := by
    change p x ∉ Set.preimage j (D.support : Set ↥Y)
    rw [hSupp]
    intro hvx
    exact (PrimeSpectrum.mem_basicOpen a (p x)).mp hx
      (((PrimeSpectrum.mem_zeroLocus (p x) (J : Set R)).mp hvx) ha)
  have hpx : b (l (e.inv x)) = j (p x) := by
    have h := congrArg (fun g : P ⟶ Y => g (e.inv x)) hOver
    have he : e.hom (e.inv x) = x := by
      change e.hom (e.inv x) = (𝟙 (Proj (reesAlgebra.grade J))) x
      exact (Scheme.Hom.comp_apply e.inv e.hom x).symm.trans
        (congrArg (fun g : Proj (reesAlgebra.grade J) ⟶ Proj (reesAlgebra.grade J) =>
          g x) e.inv_hom_id)
    simpa only [Scheme.Hom.comp_apply, he] using h
  exact hpx.symm ▸ hxW

end
end BiranII.SelectedNativeReesArmIntegral
