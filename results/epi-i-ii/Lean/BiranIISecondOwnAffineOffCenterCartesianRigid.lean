import BiranIIOpenChartOffSupportSeam

/-! Cartesian seam of the original cover once the exact arrows are fixed.
The first ambient projection and the open-side projection are both retained. -/
namespace BiranII.SecondOwnAffineOffCenterCartesianRigid
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OpenChartOffSupportSeam
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private theorem same_mixed_square_remove_mono {T P U X : Scheme.{u}}
    (m : T ⟶ P) (r : P ⟶ U) (i : T ⟶ U) (b : U ⟶ X) [Mono b]
    (h : IsPullback m (𝟙 T) (r ≫ b) (i ≫ b)) : IsPullback m (𝟙 T) r i := by
  have hc : m ≫ r = 𝟙 T ≫ i := (cancel_mono b).mp (by
    simpa only [Category.assoc] using h.w)
  have hb : IsPullback i (𝟙 T) b (i ≫ b) :=
    IsPullback.of_vert_isIso_mono ⟨(Category.id_comp _).symm⟩
  have h' : IsPullback m (𝟙 T ≫ 𝟙 T) (r ≫ b) (i ≫ b) := by
    simpa only [Category.id_comp] using h
  exact h'.of_bot hc hb

theorem rigid_own_off_center_cartesian
    {P S X : Scheme.{u}} (j : S ⟶ X) [IsOpenImmersion j] (p : P ⟶ S)
    (V O : X.Opens) (hV : O ≤ V) (hRange : O ≤ j.opensRange)
    (hIso : IsIso (p ∣_ (j ⁻¹ᵁ O)))
    (bX : P ⟶ X) (bV : P ⟶ V.toScheme)
    (hX : p ≫ j = bX) (hVx : bV ≫ V.ι = bX) :
    ∃ γ : O.toScheme ⟶ P,
      IsPullback γ (𝟙 O.toScheme) bX O.ι ∧
      IsPullback γ (𝟙 O.toScheme) bV (X.homOfLE hV) := by
  let γ : O.toScheme ⟶ P := offSupportSeamLift j O hRange p hIso
  have H₀ : IsPullback γ (𝟙 O.toScheme) (p ≫ j) O.ι :=
    offSupportSeam_cartesian j O hRange p hIso
  have H : IsPullback γ (𝟙 O.toScheme) bX O.ι := hX ▸ H₀
  let i : O.toScheme ⟶ V.toScheme := X.homOfLE hV
  have hi : i ≫ V.ι = O.ι := X.homOfLE_ι hV
  have H' : IsPullback γ (𝟙 O.toScheme) (bV ≫ V.ι) (i ≫ V.ι) := by
    rw [hVx, hi]
    exact H
  exact ⟨γ, H, same_mixed_square_remove_mono γ bV i V.ι H'⟩

end
end BiranII.SecondOwnAffineOffCenterCartesianRigid
