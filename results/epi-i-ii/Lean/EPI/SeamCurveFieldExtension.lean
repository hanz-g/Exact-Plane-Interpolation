import EPI.SeamCurveFieldValuation

/-! The induced map on proper models extends the specified chart over the ground field. -/
namespace EPI.Incidence.Coble.CurveField
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
universe u
variable {K : Type u} [Field K] {X Y S : Scheme.{u}}
def restriction (K : Type u) [Field K] [S.Over (Spec (.of K))] [X.Over (Spec (.of K))]
    [IsIntegral S] [IsIntegral X] (i : S ⟶ X) [IsOpenImmersion i] [i.IsOver (Spec (.of K))] :
    X.functionField ≃ₐ[K] S.functionField :=
  AlgEquiv.ofBijective (i.functionFieldAlgHom K) i.functionFieldEquiv.bijective

variable [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))] [S.Over (Spec (.of K))]
variable [IsIntegral X] [IsIntegral Y] [IsIntegral S]
theorem same (K : Type u) [Field K] [S.Over (Spec (.of K))] [X.Over (Spec (.of K))]
    [IsSeparated (X ↘ Spec (.of K))] {i j : S ⟶ X} [IsDominant i] [IsDominant j]
    [i.IsOver (Spec (.of K))] [j.IsOver (Spec (.of K))]
    (h : ∀ a, i.functionFieldAlgHom K a = j.functionFieldAlgHom K a) : i = j := by
  apply Scheme.Hom.ext_of_functionFieldMap_eq (Spec (.of K))
  ext a
  exact h a

theorem extends_chart (K : Type u) [Field K]
    [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))] [S.Over (Spec (.of K))]
    [IsProper (Y ↘ Spec (.of K))] (i : S ⟶ X) (j : S ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j] [i.IsOver (Spec (.of K))] [j.IsOver (Spec (.of K))]
    (v : ∀ x : X, ValuationRing (X.presheaf.stalk x)) :
    i ≫ Scheme.homOfFunctionFieldAlgHom v
      ((restriction K j).trans (restriction K i).symm).toAlgHom = j := by
  apply same K
  intro a
  rw [Scheme.Hom.functionFieldAlgHom_comp,Scheme.functionFieldAlgHom_homOfFunctionFieldAlgHom]
  exact (restriction K i).apply_symm_apply ((restriction K j) a)

end
end EPI.Incidence.Coble.CurveField
