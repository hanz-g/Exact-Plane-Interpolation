import BiranIINativeBaseWeightedIdealTwoCuts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! The actual off-center factor of the original weighted marked
ideal is a unit on both sides of the Cartesian off-center identity.
This reads support of the original center, not a support guessed from
the weighted ideal (weights may vanish). -/
namespace BiranII.NativeWeightedSelectedOffCenter
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.IdealSheafData
open BiranII.NativeBaseWeightedIdealMap BiranII.NativeBaseWeightedIdealTwoCuts
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_weighted_selected_off_center
    {X Y Y₀ Y₁ : Scheme.{u}} (D : Y.IdealSheafData)
    {ι : Type v} (J : ι → Y.IdealSheafData) (hD : ∀ i, D ≤ J i)
    (s : Finset ι) (w : ι → ℕ)
    (e₀ : Y₀ ⟶ Y) (e₁ : Y₁ ⟶ Y₀)
    (p : X ⟶ Y₁) (W : Y₁.Opens) (off : W.toScheme ⟶ X)
    (HO : IsPullback (𝟙 W.toScheme) off W.ι p)
    (hW : W = ((D.comap e₀).comap e₁).support.compl)
    (H : X.IdealSheafData)
    (hH : H = (((∏ i ∈ s, J i ^ w i).comap e₀).comap e₁).comap p) :
    H.comap off = ⊤ ∧ (((∏ i ∈ s, J i ^ w i).comap e₀).comap e₁).comap W.ι = ⊤ := by
  let K : Y₁.IdealSheafData := ((∏ i ∈ s, J i ^ w i).comap e₀).comap e₁
  have hDu : (((D.comap e₀).comap e₁).comap W.ι) = ⊤ :=
    actual_native_ideal_unit_on_exact_complement _ W hW
  have hd : D.comap (W.ι ≫ e₁ ≫ e₀) = ⊤ := by
    rw [comap_comp,comap_comp]
    exact hDu
  have hk : K.comap W.ι = ⊤ := by
    change (((∏ i ∈ s, J i ^ w i).comap e₀).comap e₁).comap W.ι = ⊤
    rw [← comap_comp,← comap_comp,Category.assoc]
    exact actual_native_weighted_ideal_unit_of_center_unit (W.ι ≫ e₁ ≫ e₀) D J hD s w hd
  have hOff : off ≫ p = W.ι := HO.w.symm.trans (Category.id_comp W.ι)
  refine ⟨?_,hk⟩
  rw [hH,← comap_comp,hOff]
  exact hk

end
end BiranII.NativeWeightedSelectedOffCenter
