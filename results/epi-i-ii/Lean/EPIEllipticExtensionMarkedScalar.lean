import EPIEllipticExtensionEquivalent
import EPIRigidSectionEquation

/-! The scalar on the distinguished line is determined by an arbitrary map of middle terms. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
variable {A B M N : X.Modules}
open Module


theorem nonzero_mono (r : finrank K Γ(M,⊤) = 1) (j : unitLine X ⟶ M) [Mono j] :
    M.unitHomEquivTop j ≠ 0 := by
  have := Module.nontrivial_of_finrank_pos (show 0 < finrank K Γ(M,⊤) by omega)
  obtain ⟨s,h⟩ := exists_ne (0 : Γ(M,⊤))
  intro h0
  have z : j = 0 := M.unitHomEquivTop.injective (h0.trans M.unitHomEquivTop_zero.symm)
  have q : 𝟙 (unitLine X) = 0 := (cancel_mono j).mp (by rw [Category.id_comp,zero_comp,z])
  let f : unitLine X ⟶ M := M.unitHomEquivTop.symm s
  have p : f = 0 := by rw [← Category.id_comp f,q,zero_comp]
  exact h ((M.unitHomEquivTop.apply_symm_apply s).symm.trans
    ((congrArg M.unitHomEquivTop p).trans M.unitHomEquivTop_zero))

theorem one_section (r : finrank K Γ(M,⊤) = 1) (j : unitLine X ⟶ M) [Mono j]
    (b : unitLine X ⟶ M) :
    ∃! a : K, j ≫ M.globalSectionsSmul (baseRingToGlobalSections K X a) = b := by
  have u := nonzero_mono r j
  obtain ⟨a,p⟩ := exists_smul_eq_of_finrank_eq_one r u (M.unitHomEquivTop b)
  have s (c : K) :
      M.unitHomEquivTop (j ≫ M.globalSectionsSmul (baseRingToGlobalSections K X c)) =
        c • M.unitHomEquivTop j :=
    (unitHomEquivTop_comp _ j _).trans (globalSectionsSmul_app_top_apply M _ _)
  refine ⟨a,M.unitHomEquivTop.injective ((s a).trans p),fun c h => ?_⟩
  exact smul_left_injective K u ((s c).symm.trans ((congrArg M.unitHomEquivTop h).trans p.symm))

end
end EPI.ExtRow
