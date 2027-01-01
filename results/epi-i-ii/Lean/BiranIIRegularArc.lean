import BiranIIArcs

/-! A scalar function on configurations and a putative Taylor series
    are represented by one regular function, not independent data. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K A U ι : Type*} [Field K] [CommRing A] [Algebra K A]
  (ev : U → A →ₐ[K] K) (σ : ι → A →ₐ[K] PowerSeries K)

def regularArc (f : (ι → U) → K) (y : ℕ → K) : Prop :=
  ∃ P : CoordRing K A ι, (∀ x, chartEval ev x P = f x) ∧
    ∀ r, PowerSeries.coeff r (chartArc K σ P) = y r

variable {W : Type*} [AddCommGroup W] [Module K W]

def vectorArc (F : (ι → U) → W) (E : ℕ → W) : Prop :=
  ∀ c : W →ₗ[K] K, regularArc ev σ (fun x => c (F x)) (fun r => c (E r))

theorem regular_arc_sum {T : Type*} [Fintype T] (f : T → (ι → U) → K) (y : T → ℕ → K)
    (h : ∀ i, regularArc ev σ (f i) (y i)) :
    regularArc ev σ (fun x => ∑ i, f i x) (fun r => ∑ i, y i r) := by
  choose P hp he using h
  refine ⟨∑ i, P i,?_,?_⟩
  · intro x
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hp i x
  · intro r
    rw [map_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => he i r

theorem regular_arc_scalar {f : (ι → U) → K} {y : ℕ → K} (h : regularArc ev σ f y) :
    vectorArc ev σ f y := by
  intro c
  obtain ⟨P,hp,he⟩ := h
  refine ⟨MvPolynomial.C (c 1) * P,?_,?_⟩
  · intro x
    rw [map_mul,hp]
    have e : chartEval ev x (MvPolynomial.C (c 1)) = c 1 := MvPolynomial.aeval_C _ _
    rw [e]
    simpa only [smul_eq_mul,mul_one,mul_comm] using (c.map_smul (f x) 1).symm
  · intro r
    rw [map_mul]
    have e : chartArc K σ (MvPolynomial.C (c 1)) = PowerSeries.C (c 1) :=
      MvPolynomial.aeval_C _ _
    rw [e,PowerSeries.coeff_C_mul,he]
    simpa only [smul_eq_mul,mul_one,mul_comm] using (c.map_smul (y r) 1).symm

theorem regular_arc_pi {T : Type*} [Fintype T] {Y : T → Type*}
    [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)]
    {F : (ι → U) → ∀ i, Y i} {E : ℕ → ∀ i, Y i}
    (h : ∀ i, vectorArc ev σ (fun x => F x i) (fun r => E r i)) :
    vectorArc ev σ F E := by
  classical
  intro c
  have g := regular_arc_sum ev σ _ _ (fun i => h i (c.comp (single K Y i)))
  simpa only [comp_apply,single_apply,← map_sum,Finset.univ_sum_single] using g

end
end BiranII
