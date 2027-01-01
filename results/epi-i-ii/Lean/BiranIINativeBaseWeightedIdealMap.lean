import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! Actual weighted base ideal powers transport along the literal
coefficient Spec map; on the actual center-free open every labelled
weighted factor is the unit ideal. No Rees model is substituted. -/
namespace BiranII.NativeBaseWeightedIdealMap
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_affine_ideal_power_coeff_map
    {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (J : Ideal A) (n : ℕ) :
    ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker ^ n).comap
      (Spec.map (CommRingCat.ofHom f)) =
      ofIdealTop (((J.map f) ^ n).map (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom) := by
  have hK : ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker).comap
      (Spec.map (CommRingCat.ofHom f)) =
      ofIdealTop ((J.map f).map (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom) := by
    simp only [Scheme.Hom.ker_Spec_map]
    rw [Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv]
    change ofIdealTop ((((Ideal.Quotient.mk J).ker).map f).map
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom) = _
    rw [Ideal.mk_ker]
  rw [comap_pow,hK,← ofIdealTop_pow,← Ideal.map_pow]

theorem actual_native_weighted_ideal_unit_of_center_unit
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData)
    {ι : Type v} (J : ι → Y.IdealSheafData) (hI : ∀ i, I ≤ J i)
    (s : Finset ι) (n : ι → ℕ) (h : I.comap f = ⊤) :
    (∏ i ∈ s, J i ^ n i).comap f = ⊤ := by
  have hJ (i : ι) : (J i).comap f = ⊤ :=
    top_unique (h ▸ comap_mono f (hI i))
  rw [comap_prod]
  simp only [comap_pow,hJ]
  apply Finset.prod_eq_one
  intro i _
  exact one_pow _
end
end BiranII.NativeBaseWeightedIdealMap
