import EPI.SeamCurveFieldExtension

/-! The isomorphism of complete smooth models agrees with the original nonempty chart. -/
namespace EPI.Incidence.Coble.CurveField
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
universe u
variable {K : Type u} [Field K] {X Y S : Scheme.{u}}
variable [IsIntegral X] [IsIntegral Y] [IsIntegral S]

theorem of_chart (K : Type u) [Field K]
    [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))] [S.Over (Spec (.of K))]
    [IsProper (X ↘ Spec (.of K))] [IsProper (Y ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K))]
    (i : S ⟶ X) (j : S ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j] [i.IsOver (Spec (.of K))] [j.IsOver (Spec (.of K))] :
    ∃ e : X ≅ Y, e.hom ≫ Y ↘ Spec (.of K) = X ↘ Spec (.of K) ∧ i ≫ e.hom = j := by
  let e := Scheme.isoOfFunctionFieldAlgEquiv (valuation K X) (valuation K Y)
    ((restriction K j).trans (restriction K i).symm)
  exact ⟨e,(Scheme.Hom.isOver_iff _).mp (inferInstanceAs (e.hom.IsOver _)),
    extends_chart K i j (valuation K X)⟩

omit [IsIntegral S] in
theorem extend (p : X ⟶ SpecOf K) (q : Y ⟶ SpecOf K) [IsProper p] [IsProper q]
    [SmoothOfRelativeDimension 1 p] [SmoothOfRelativeDimension 1 q]
    (i : S ⟶ X) (j : S ⟶ Y) [Nonempty S] [IsOpenImmersion i] [IsOpenImmersion j]
    (h : i ≫ p = j ≫ q) :
    ∃ e : X ≅ Y, e.hom ≫ q = p ∧ i ≫ e.hom = j := by
  have := isIntegral_of_isOpenImmersion i
  let : X.Over (Spec (.of K)) := ⟨p⟩
  let : Y.Over (Spec (.of K)) := ⟨q⟩
  let : S.Over (Spec (.of K)) := ⟨i ≫ p⟩
  have : i.IsOver (Spec (.of K)) := (Scheme.Hom.isOver_iff _).mpr rfl
  have : j.IsOver (Spec (.of K)) := (Scheme.Hom.isOver_iff _).mpr h.symm
  have : IsProper (X ↘ Spec (.of K)) := inferInstanceAs (IsProper p)
  have : IsProper (Y ↘ Spec (.of K)) := inferInstanceAs (IsProper q)
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 p)
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 q)
  exact of_chart K i j

end
end EPI.Incidence.Coble.CurveField
