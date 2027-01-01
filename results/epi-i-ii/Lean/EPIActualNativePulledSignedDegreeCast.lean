import EPIActualNativePulledProjGeneratorLERatio

/-! The native pulled signed chart generator survives the exact
degree equality and its actual pullback map of eqToIso. -/
noncomputable section
namespace EPI.ActualNativePullbackSections
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u v
variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G] {X : Scheme.{u}}

theorem actual_native_pulled_signed_generator_degree_cast
    (p : X ⟶ Proj G) (n n' : ℤ) (hn : n = n') {f : A} (hf : f ∈ G 1)
    (V : (Proj G).Opens) (hV : V ≤ Proj.basicOpen G f) (T : X.Opens)
    (hT : T ≤ p ⁻¹ᵁ V) :
    ((pullback p).map (eqToIso (congrArg (Proj.twistingSheaf G) hn)).hom).app T
      (actualNativePullSectionLE p (Proj.twistingSheaf G n) V T hT
        (Proj.twistingSheaf.epiThinChartGenerator n f hf V hV)) =
      actualNativePullSectionLE p (Proj.twistingSheaf G n') V T hT
        (Proj.twistingSheaf.epiThinChartGenerator n' f hf V hV) := by
  subst n'
  change ((pullback p).map (𝟙 (Proj.twistingSheaf G n))).app T _ = _
  have hm : (pullback p).map (𝟙 (Proj.twistingSheaf G n)) =
      𝟙 ((pullback p).obj (Proj.twistingSheaf G n)) := (pullback p).map_id _
  rw [hm]
  rfl

end EPI.ActualNativePullbackSections
