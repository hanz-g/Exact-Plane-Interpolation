import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-! Vanishing of global sections is unchanged by the pullback comparison. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {X Y Z : Scheme.{u}}

theorem comp_zero (f : X ⟶ Y) (g : Y ⟶ Z) {l : X ⟶ Z} (h : f ≫ g = l)
    (M : Z.Modules) (s : Γ(M,⊤)) :
    f.pullbackSections ((pullback g).obj M) ⊤ (g.pullbackSections M ⊤ s) = 0 ↔
      l.pullbackSections M ⊤ s = 0 := by
  rw [← g.pullbackSections_comp_of_eq M f h]
  have hz {N N' : X.Modules} (e : N ≅ N') (t : Γ(N,⊤)) :
      e.hom.app ⊤ t = 0 ↔ t = 0 := by
    refine ⟨fun he => ?_,fun he => he ▸ map_zero (e.hom.app ⊤).hom⟩
    apply (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).injective
    exact he.trans (map_zero (e.hom.app ⊤).hom).symm
  exact (hz ((pullbackComp f g).app M).symm _).trans
    (hz ((pullbackCongr h).app M).symm _)

end
end EPI.Incidence.Coble.Hartogs
