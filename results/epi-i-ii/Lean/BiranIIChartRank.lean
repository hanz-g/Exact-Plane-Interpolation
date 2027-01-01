import BiranIISeparateLabels

/-! From formal labelled points with pairwise different arcs to an
    actual principal open set of pairwise distinct configurations. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K A U ι V W : Type*} [Field K] [CommRing A] [Algebra K A] [Fintype ι]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K W] [Nonempty U]
  (ev : U → A →ₐ[K] K) (σ : ι → A →ₐ[K] PowerSeries K)
  (L : Type*) [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]

theorem labelled_open (h : ∀ a, (∀ p, ev p a = 0) → a = 0)
    (hs : Function.Injective σ) (D : (ι → U) → V →ₗ[K] W) (E : ℕ → V →ₗ[K] W)
    (hv : ∀ v, vectorArc ev σ (fun x => D x v) (fun j => E j v)) :
    principalOn (chartEval ev)
      (fun p : ι → U => Function.Injective p ∧ finrank K (ker (D p)) ≤
        finrank L (ker (genericMap L E))) := by
  choose M hm he using fun i j => hv (finBasis K V j) ((finBasis K W).coord i)
  let arc := (algebraMap (PowerSeries K) L).comp (chartArc K σ)
  have ha : ∀ a, (∀ p, chartEval ev p a = 0) → arc a = 0 := by
    intro a hz
    rw [show arc a = algebraMap (PowerSeries K) L (chartArc K σ a) from rfl,
      chart_density ev h σ a hz,map_zero]
  have hM (i j) : arc (M i j) =
      algebraMap (PowerSeries K) L (rowSeries E (finBasis K V j) ((finBasis K W).coord i)) := by
    apply congrArg (algebraMap (PowerSeries K) L)
    ext r
    exact (he i j r).trans (row_coeff _ _ _ _).symm
  obtain ⟨b,hb,hi⟩ := distinguish_labels ev σ hs
  have hb' : arc b ≠ 0 := fun hz => hb (IsFractionRing.to_map_eq_zero_iff.mp hz)
  obtain ⟨a,ha',hp⟩ := arc_locus (chartEval ev) D L E M (fun p i j => hm i j p) arc ha hM b hb'
  exact ⟨a,ha',fun p hpa => ⟨hi p (hp p hpa).1,(hp p hpa).2⟩⟩

end
end BiranII
