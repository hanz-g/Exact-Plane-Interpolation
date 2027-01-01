import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

namespace BiranII.WeightedHorizontalComplement
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

theorem weighted_original_ideals_unit_off_unweighted_center
    {X Z : Scheme.{u}} {ν : Type w} (J : ν → X.IdealSheafData)
    (s : Finset ν) (n : ν → ℕ) (f : Z ⟶ X)
    (h : (⨅ a, J a).comap f = ⊤) :
    (∏ a ∈ s, (J a) ^ n a).comap f = ⊤ := by
  have hOne (a : ν) : (J a).comap f = 1 := by
    have hle : (⨅ b, J b).comap f ≤ (J a).comap f :=
      Scheme.IdealSheafData.comap_mono f (iInf_le J a)
    exact (top_unique (h ▸ hle)).trans Scheme.IdealSheafData.one_eq_top.symm
  rw [Scheme.IdealSheafData.comap_prod]
  simp only [Scheme.IdealSheafData.comap_pow, hOne, one_pow, Finset.prod_const_one]
  exact Scheme.IdealSheafData.one_eq_top

theorem original_weighted_ideals_on_center_complement
    {X Z : Scheme.{u}} {ν : Type w} (J : ν → X.IdealSheafData)
    (s : Finset ν) (n : ν → ℕ) (f : Z ⟶ X)
    (hf : f ⁻¹ᵁ (⨅ a, J a).support.compl = ⊤) :
    (∏ a ∈ s, (J a) ^ n a).comap f = ⊤ :=
  weighted_original_ideals_unit_off_unweighted_center J s n f
    ((Scheme.IdealSheafData.comap_eq_top_iff _ _).mpr hf)

end
end BiranII.WeightedHorizontalComplement
