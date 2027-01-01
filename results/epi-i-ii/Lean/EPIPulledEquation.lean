import EPIPlaneTwistChange

/-! Identify a pulled-back equation before making a choice of scalar. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {X Y : Scheme.{u}} (j : X ⟶ Y) {L T : X.Modules} {N P : Y.Modules}

theorem compare_sections (b : L ⟶ T) (a : N ⟶ P)
    (k : L ≅ (pullback j).obj N) (l : (pullback j).obj P ≅ T)
    (h : k.hom ≫ (pullback j).map a = b ≫ l.inv) (r : Γ(N,⊤)) :
    b.app ⊤ (k.inv.app ⊤ (pullTop j N r)) =
      l.hom.app ⊤ (pullTop j P (a.app ⊤ r)) := by
  have z : k.inv ≫ b = (pullback j).map a ≫ l.hom := by
    rw [← cancel_epi k.hom,Iso.hom_inv_id_assoc,← Category.assoc,h,
      Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact (congrArg (fun f : (pullback j).obj N ⟶ T => f.app ⊤ (pullTop j N r)) z).trans
    (congrArg (l.hom.app ⊤) (j.pullbackSections_naturality _ ⊤ a r))

end
end EPI.Incidence.Coble.Hartogs
