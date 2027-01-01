import EPI.EndpointMultipliers

/-! Growth of plane sections with prescribed infinitely near orders over a field of
characteristic zero. -/
namespace EPI.Endpoint
open BiranII Module LinearMap
noncomputable section
set_option autoImplicit false

open EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {f g : R K} {i : Fin 2} {s u : ℕ}

open EPI.Quartet EPI.Quartet.Cluster
variable {I J : Type*} [CharZero K] (u : J ⊕ I → K × K) (n : J → ℕ)
  (q : I → Cluster K) (w : I → Orders)

def series : ℕ → Submodule K (R K)
  | 0 => ⊥
  | d+1 => planeSystem u n q d w

instance series_finite (d : ℕ) : Module.Finite K (series u n q w d) := by
  cases d <;> rw [series] <;> infer_instance

theorem mem_series (d : ℕ) (f : R K) :
    f ∈ series u n q w d ↔ (f = 0 ∨ f.totalDegree < d) ∧
      (∀ t, f ∈ markedIdeal (u (.inl t)) ^ n t) ∧
      ∀ i, withOrders (q i) (u (.inr i)) (w i) f := by
  cases d with
  | zero =>
    rw [series,Submodule.mem_bot]
    constructor
    · rintro rfl
      refine ⟨Or.inl rfl,fun _ => zero_mem _,fun i => ⟨zero_mem _,fun j _ _ => ?_⟩⟩
      rw [map_zero,map_zero]
      exact dvd_zero _
    · rintro ⟨e,_⟩
      exact e.resolve_right (Nat.not_lt_zero _)
  | succ d =>
    rw [series,mem_planeSystem]
    refine and_congr_left fun _ => ?_
    constructor
    · exact fun e => Or.inr (Nat.lt_succ_of_le e)
    · rintro (rfl|a)
      · simp
      · exact Nat.le_of_lt_succ a

theorem series_filtered : Filtered (series u n q w) := by
  constructor
  · rfl
  · intro d f e
    rw [series,mem_planeSystem] at e
    exact e.1
  · intro d f
    rw [mem_series,series,mem_planeSystem]
    constructor
    · rintro ⟨l,r⟩
      have b : f.totalDegree ≤ d := by rcases l with rfl|a; simp; exact a.le
      exact ⟨⟨b,r⟩,(vanish b).mpr l⟩
    · rintro ⟨⟨d,r⟩,e⟩
      exact ⟨(vanish d).mp e,r⟩
  · intro d f a i
    rw [series,mem_planeSystem] at a
    rw [series,mem_planeSystem]
    refine ⟨?_,fun t => Ideal.mul_mem_left _ _ (a.2.1 t),
      fun j => preserve _ _ _ (a.2.2 j) i⟩
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X,Nat.add_comm]
    exact Nat.add_le_add_right a.1 _

def dimensions (s : ℕ) := finrank K (series u n q w s)

theorem leading_growth : Profile (dimensions u n q w) :=
  (series_filtered u n q w).profile

theorem plane_bound {L σ t p d : ℕ}
    (a : Tests (dimensions u n q w) L σ t p)
    (h : Special (dimensions u n q w) L d) :
    Estimate (dimensions u n q w) L d σ t ∨
      Estimate (dimensions u n q w) L d (σ+2*t+p) (t+p) :=
  a.either_bound (leading_growth u n q w) h

end
end EPI.Endpoint
