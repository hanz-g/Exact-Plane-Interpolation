import EPIActualNativeCartierLinePullbackInclusion
import EPISectionThroughIdeal
import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic

/-! Pull back a twist by a Cartier ideal together with its inclusion. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory MonoidalCategory AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativeCartierLinePullbackInclusion
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.Monoidal
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u

variable {X Y : Scheme.{u}} (j : X ⟶ Y)
    {H : Y.IdealSheafData} {C : X.IdealSheafData} {M : Y.Modules} {N : X.Modules}

theorem twist_iso (e : N ≅ (pullback j).obj M)
    (u : H.comap j = C) (a : H.IsEffectiveCartier) (b : C.IsEffectiveCartier) :
    ∃ g : N ⊗ C.sheaf ≅ (pullback j).obj (M ⊗ H.sheaf),
      g.hom ≫ (pullback j).map (includeIdeal M H) = includeIdeal N C ≫ e.hom := by
  obtain ⟨k,hk⟩ := actual_native_cartier_line_pullback_with_inclusion
    j H C u a b (Iso.refl _)
  replace hk := hk.trans (Category.id_comp C.sheafι)
  refine ⟨tensorIso e k ≪≫ μIso (pullback j) M H.sheaf, ?_⟩
  change ((e.hom ⊗ₘ k.hom) ≫ μ (pullback j) M H.sheaf) ≫
    (pullback j).map (M ◁ H.sheafι ≫ (ρ_ M).hom) = (N ◁ C.sheafι ≫ (ρ_ N).hom) ≫ e.hom
  erw [Functor.map_comp, Category.assoc, ← μ_natural_right_assoc, tensorHom_def,
    Category.assoc, ← whiskerLeft_comp_assoc]
  have h : k.hom ≫ (pullback j).map H.sheafι = C.sheafι ≫ ε (pullback j) := by
    erw [pullback_ε, ← hk, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  erw [h, whiskerLeft_comp, Category.assoc, ← right_unitality,
    ← whisker_exchange_assoc, rightUnitor_naturality]
  exact (Category.assoc (N ◁ C.sheafι) (ρ_ N).hom e.hom).symm

end
end EPI.Incidence.Coble.Hartogs
