import EPI.ScaleArc

/-! Coordinate projections for labelled points on a differential chart.
Constant labels and scaled moving labels can coexist in a single arc. -/
namespace EPI.Collision
open BiranII Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]
  {J : ∀ j, Layer K j →ₗ[K] Z} {k j : ℕ}
variable {A X τ ι : Type*} [CharZero K] [CommRing A] [Algebra K A]
  (T : Frame K A) (ev : X → A →ₐ[K] K) (D : V →ₗ[K] A) (n : ι → ℕ)
  (σ : τ → A →ₐ[K] PowerSeries K) (l : ι → τ)

omit [CharZero K] in
theorem regular_pair {W : Type*} [AddCommGroup W] [Module K W]
    {f : (τ → X) → Z} {g : (τ → X) → W} {a : ℕ → Z} {b : ℕ → W}
    (u : vectorArc ev σ f a) (w : vectorArc ev σ g b) :
    vectorArc ev σ (fun x => (f x,g x)) (fun d => (a d,b d)) := by
  intro c
  obtain ⟨P,hP,rP⟩ := u (c.comp (inl K Z W))
  obtain ⟨Q,hQ,rQ⟩ := w (c.comp (inr K Z W))
  refine ⟨P+Q,fun x => ?_,fun d => ?_⟩
  · rw [map_add,hP,hQ]
    simp [← map_add]
  · rw [map_add,map_add,rP,rQ]
    simp [← map_add]

variable [Fintype ι]

theorem regular_moving (s : Scale K) (u : X) (p : ι → K × K)
    (h : ∀ i, σ (l i) = s.move T (ev u) (p i)) (v : V) :
    vectorArc ev σ (fun x => chartJets T ev D n (x ∘ l) v)
      (fun r => s.series (movingJet (chartSymbol T ev D u) n p) r v) := by
  apply regular_arc_pi
  intro i
  apply regular_arc_pi
  intro j
  apply regular_arc_pi
  intro k
  apply regular_arc_scalar
  let a := chartPartial T k.val k.rev.val (D v)
  refine ⟨MvPolynomial.X (l i,a),fun x => chart_eval_x ev x (l i) a,?_⟩
  intro r
  dsimp only
  rw [chart_arc_x,h,Scale.move,AlgHom.comp_apply,Scale.pull_coeff,Scale.series]
  split
  · dsimp only [a]
    rw [jet_taylor T (p i) (ev u) (r/s.rate) j.val (D v) k]
    rfl
  · rfl

def still (p : A →ₐ[K] K) : A →ₐ[K] PowerSeries K :=
  (Algebra.ofId K (PowerSeries K)).comp p

omit [CharZero K] in
theorem regular_fixed (u : ι → X) (h : ∀ i, σ (l i) = still (ev (u i))) (v : V) :
    vectorArc ev σ (fun x => chartJets T ev D n (x ∘ l) v)
      (fun r => (if r = 0 then chartJets T ev D n u else 0) v) := by
  apply regular_arc_pi
  intro i
  apply regular_arc_pi
  intro j
  apply regular_arc_pi
  intro k
  apply regular_arc_scalar
  let a := chartPartial T k.val k.rev.val (D v)
  refine ⟨MvPolynomial.X (l i,a),fun x => chart_eval_x ev x (l i) a,?_⟩
  intro r
  dsimp only
  rw [chart_arc_x,h]
  change PowerSeries.coeff r (PowerSeries.C (ev (u i) a)) = _
  rw [PowerSeries.coeff_C]
  split <;> rfl

end
end EPI.Collision
