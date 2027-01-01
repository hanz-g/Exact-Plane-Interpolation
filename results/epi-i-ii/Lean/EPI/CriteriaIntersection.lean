import EPI.CriteriaShifted

/-! Intersection against exceptional curves and effective plane classes.
Use the squared inequality for a nonnegative isotropic ray. The affine
section may have degree strictly below the degree of its homogeneous class. -/

namespace EPI.Quartet.Criteria
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false

open EPI.Collision
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]
  (n : J → ℕ) (q : I → Cluster K) (w : I → Orders) (keep : I → Bool)

open EPIOneMarkedRees
variable [CharZero K] (u : J ⊕ I → K × K)

def product {D : Type*} [Fintype D] (x y : D → ℕ) := ∑ i, x i * y i

theorem self_product {D : Type*} [Fintype D] (x : D → ℕ) :
    product x x = normSq x := by simp [product,normSq,pow_two]

def EffectiveAt (d : ℕ) : Prop := ∃ f : R K, f ≠ 0 ∧ f ∈ planeSystem u n q d w

omit [Fintype I] [Fintype J] in
theorem positive_iff (d : ℕ) :
    0 < dimensions u n q w (d+1) ↔ EffectiveAt n q w u d := by
  rw [dimensions,Endpoint.series,finrank_pos_iff,Submodule.nontrivial_iff_ne_bot,Submodule.ne_bot_iff]
  simp only [EffectiveAt,and_comm]

structure PlaneNef : Prop where
  support : Supported w keep
  exceptional : ∀ i, near (w i) ≤ (w i).l
  intersection : ∀ (b : J → ℕ) (y : I → Orders), Supported y keep →
    ∀ d : ℕ, EffectiveAt b q y u d →
      (product (vector n w) (vector b y))^2 ≤ normSq (vector n w) * d^2

theorem PlaneNef.low (a : PlaneNef n q w keep u) (d : ℕ)
    (e : 0 < dimensions u n q w (d+1)) : normSq (vector n w) ≤ d^2 := by
  have j := a.intersection n w a.support d ((positive_iff ..).mp e)
  rw [self_product,pow_two] at j
  by_cases l : normSq (vector n w) = 0
  · omega
  exact Nat.le_of_mul_le_mul_left j (Nat.pos_of_ne_zero l)

end
end EPI.Quartet.Criteria
