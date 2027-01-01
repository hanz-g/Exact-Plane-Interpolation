import EPIProjNegativeHomogeneousFrameCoefficient

/-! The image and injectivity of the actual negative twist
multiplication in the real projective chart are precisely the
principal ideal and regularity of its native scalar F/f. -/
noncomputable section
namespace EPI.ProjNegativeHomogeneousMultiplication
open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open EPI.ProjHomogeneousSectionFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u v
variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G]
variable {D : ℕ} {f : A} (hf : f ∈ G D) {V : (Proj G).Opens} (hV : V ≤ Proj.basicOpen G f)
variable (F : A) (hF : F ∈ G D)

abbrev negativeHomogeneousActualChartCoeff : Γ(Proj G,V) :=
  (Proj G).presheaf.map (homOfLE hV).op (Proj.awayToSection G f
    (Away.mk G hf 1 F (by simpa only [one_nsmul] using hF)))

private theorem negativeHomogeneousMultiplication_app_basis (a : Γ(Proj G,V)) :
    (negativeHomogeneousMultiplication G F hF).app V
      (negativeHomogeneousFrameLinearEquiv G hf hV a) =
        a * negativeHomogeneousActualChartCoeff G hf hV F hF := by
  change (negativeHomogeneousMultiplication G F hF).app V
    (a • inverseHomogeneousFrame G f hf hV) = _
  rw [negativeHomogeneousMultiplication_app,_root_.map_smul,
    ← negativeHomogeneousMultiplication_app,negativeHomogeneousMultiplication_on_inverse_frame]
  rfl

theorem negativeHomogeneousMultiplication_range_on_actual_chart :
    Set.range ((negativeHomogeneousMultiplication G F hF).app V) =
      (Ideal.span (Set.singleton (negativeHomogeneousActualChartCoeff G hf hV F hF)) :
        Set Γ(Proj G,V)) := by
  let e := negativeHomogeneousFrameLinearEquiv G hf hV
  let c : Γ(Proj G,V) := negativeHomogeneousActualChartCoeff G hf hV F hF
  let φ (s : Γ(Proj.twistingSheaf G (-(D : ℤ)),V)) : Γ(Proj G,V) :=
    (negativeHomogeneousMultiplication G F hF).app V s
  have hφ (r : Γ(Proj G,V)) : φ (e r) = r*c :=
    negativeHomogeneousMultiplication_app_basis G hf hV F hF r
  change Set.range φ = (Ideal.span (Set.singleton c) : Set Γ(Proj G,V))
  ext a
  constructor
  · rintro ⟨s,rfl⟩
    obtain ⟨r,hr⟩ := e.surjective s
    change φ s ∈ (Ideal.span (Set.singleton c) : Ideal Γ(Proj G,V))
    rw [← hr,hφ]
    exact Ideal.mem_span_singleton'.mpr ⟨r,rfl⟩
  · intro h
    have h' : a ∈ (Ideal.span (Set.singleton c) : Ideal Γ(Proj G,V)) := h
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton'.mp h'
    exact ⟨e r,(hφ r).trans hr⟩

theorem negativeHomogeneousMultiplication_inj_on_actual_chart
    (hReg : IsRegular (negativeHomogeneousActualChartCoeff G hf hV F hF)) :
    Function.Injective ((negativeHomogeneousMultiplication G F hF).app V) := by
  let e := negativeHomogeneousFrameLinearEquiv G hf hV
  intro s t h
  obtain ⟨a,rfl⟩ := e.surjective s
  obtain ⟨b,rfl⟩ := e.surjective t
  have h₀ : a * negativeHomogeneousActualChartCoeff G hf hV F hF =
      b * negativeHomogeneousActualChartCoeff G hf hV F hF :=
    (negativeHomogeneousMultiplication_app_basis G hf hV F hF a).symm.trans
      (h.trans (negativeHomogeneousMultiplication_app_basis G hf hV F hF b))
  exact congrArg e (hReg.right h₀)

end EPI.ProjNegativeHomogeneousMultiplication
