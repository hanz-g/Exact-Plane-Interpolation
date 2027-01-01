import Mathlib.AlgebraicGeometry.Pullbacks

namespace BiranII
open AlgebraicGeometry CategoryTheory Limits
noncomputable section
universe u

/-- A form of the cached open-cover criterion using specific pullback
charts with their exact maps, rather than the arbitrary limit model. -/
theorem schemeIsPullbackOfExplicitCharts {W X Y Z : Scheme.{u}}
    (p : W ⟶ X) (q : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) (U : X.OpenCover)
    (h : ∀ i : U.I₀, ∃ (V : Scheme.{u}) (v : V ⟶ U.X i) (w : V ⟶ W),
      IsPullback v w (U.f i) p ∧ IsPullback v (w ≫ q) (U.f i ≫ f) g) :
    IsPullback p q f g := by
  apply Scheme.isPullback_of_openCover p q f g U
  intro i
  obtain ⟨V,v,w,hV,hC⟩ := h i
  let e : V ≅ (U.pullback₁ p).X i := hV.flip.isoPullback
  have hf : e.hom ≫ U.pullbackHom p i = v := hV.flip.isoPullback_hom_snd
  have hs : e.hom ≫ (U.pullback₁ p).f i = w := hV.flip.isoPullback_hom_fst
  refine hC.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simpa only [Iso.refl_hom, Category.comp_id] using hf.symm
  · simp only [Iso.refl_hom, Category.comp_id, ← Category.assoc, hs]
  · simp
  · simp

end
end BiranII
