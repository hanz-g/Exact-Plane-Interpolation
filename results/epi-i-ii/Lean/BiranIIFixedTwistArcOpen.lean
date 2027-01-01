import BiranIIFatOpen

/-! An arc test need not move the labels to distinct points.
First specialize a minor, then intersect with the distinct locus. -/
namespace BiranII.FixedTwist
open Module LinearMap
set_option autoImplicit false
noncomputable section
variable {K A U ι V : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  [Fintype ι] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nonempty U]
  (ev : U → A →ₐ[K] K) (C : V →ₗ[K] A) (T : Frame K A) (n : ι → ℕ)
  (L : Type*) [Field L] [Algebra (PowerSeries K) L]

omit [Nonempty U] in
theorem sections_lower (ht : ∀ z, cotangentSpan T (ev z)) (x : ι → U) :
    finrank K V - jetLength n ≤ finrank K (fatAtMany ev C n x) := by
  have a := (chartJets T ev C n x).finrank_range_add_finrank_ker
  have b := (range (chartJets T ev C n x)).finrank_le
  rw [chart_ker_is_fat ev C T (fun v => cotangent_euler _ _ (ht v))] at a
  rw [target_dimension] at b
  omega

variable [IsDomain A]
theorem principal_arc (sep : ∀ a, (∀ z, ev z a = 0) → a = 0)
    (ht : ∀ z, cotangentSpan T (ev z)) (σ : ι → A →ₐ[K] PowerSeries K)
    (E : ℕ → V →ₗ[K] Targets K n)
    (hv : ∀ v, vectorArc ev σ (fun x => chartJets T ev C n x v) (fun j => E j v)) :
    principalOn (chartEval ev) (fun x : ι → U => Function.Injective x ∧
      finrank K (fatAtMany ev C n x) ≤ finrank L (ker (genericMap L E))) := by
  let D := chartJets T ev C n
  choose M hm he using fun i j => hv (finBasis K V j) ((finBasis K (Targets K n)).coord i)
  let arc := (algebraMap (PowerSeries K) L).comp (chartArc K σ)
  have ha : ∀ a, (∀ p, chartEval ev p a = 0) → arc a = 0 := by
    intro a hz
    rw [show arc a = algebraMap (PowerSeries K) L (chartArc K σ a) from rfl,
      chart_density ev sep σ a hz,map_zero]
  have hM (i j) : arc (M i j) =
      algebraMap (PowerSeries K) L (rowSeries E (finBasis K V j) ((finBasis K _).coord i)) := by
    apply congrArg (algebraMap (PowerSeries K) L)
    ext r
    exact (he i j r).trans (row_coeff _ _ _ _).symm
  obtain ⟨_,⟨x,hx⟩,h⟩ := arc_locus (chartEval ev) D L E M
    (fun y i j => hm i j y) arc ha hM 1 (by rw [map_one];exact one_ne_zero)
  have b := (h x hx).2
  rw [show D = chartJets T ev C n from rfl,
    chart_ker_is_fat ev C T (fun v => cotangent_euler _ _ (ht v))] at b
  obtain ⟨a,ha,f⟩ := witness_distinct ev C T n sep ht x
  exact ⟨a,ha,fun y hy => ⟨(f y hy).1,le_trans (f y hy).2 b⟩⟩

end
end BiranII.FixedTwist
