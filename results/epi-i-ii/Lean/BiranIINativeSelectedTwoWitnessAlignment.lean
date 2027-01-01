import BiranIINativeSelectedProjectionUniqueness

/-! The two independent original geometric endpoint witnesses give
the same actual selected blowdown and the same selected canonical
plane map once the ambient equality has been retained. This is an
arrow comparison; no arbitrary identification of projective planes. -/
namespace BiranII.NativeSelectedTwoWitnessAlignment
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_selected_two_witnesses_agree
    {B E V B₀ T Z P : Scheme.{u}}
    (g : B ⟶ B₀) (b₀ : B₀ ⟶ V) (e : E ⟶ V) [Mono e]
    (b b' : B ⟶ E) (H : IsPullback g b b₀ e) (H' : IsPullback g b' b₀ e)
    (l l' : V ⟶ T) (j : T ⟶ Z) [Mono j] (a : E ⟶ Z)
    (hA : (e ≫ l) ≫ j = a) (hA' : (e ≫ l') ≫ j = a)
    (q q' : T ⟶ P) (hq : q = q') :
    b = b' ∧ (e ≫ l) ≫ q = (e ≫ l') ≫ q' := by
  have hb : b = b' := (cancel_mono e).mp (H.w.symm.trans H'.w)
  have hl : e ≫ l = e ≫ l' := (cancel_mono j).mp (hA.trans hA'.symm)
  exact ⟨hb, by rw [hl,hq]⟩

end
end BiranII.NativeSelectedTwoWitnessAlignment
