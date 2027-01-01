import EPI.AsymptoticLimits

/-! A relative nef neighborhood in the degree-one slice gives the integral intersection tests. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology

variable {K I J : Type*} [Field K] [CharZero K] [Fintype I] [Fintype J]
  (u : J ⊕ I → K × K) (f q : I → Cluster K)

def agrees : Prop :=
  ∀ (b : J → ℕ) (y : I → Orders) (d : ℕ), EffectiveAt b q y u d ↔ EffectiveAt b f y u d

def pair {D : Type*} [Fintype D] (z : D → ℝ) (y : D → ℕ) : ℝ :=
  ∑ i, z i * y i

structure Intersections (z : Input J I) : Prop where
  exceptional : ∀ i, 0 ≤ excess z i
  effective : ∀ (b : J → ℕ) (y : I → Orders) (d : ℕ),
    EffectiveAt b f y u d → (pair z (vector b y))^2 ≤ (d:ℝ)^2

def Neighborhood (z : Input J I) : Prop :=
  ∀ᶠ w in 𝓝[slice (Labels J I)] z, Intersections u f w

theorem pair_ray {D : Type*} [Fintype D] (m y : D → ℕ) (r : ℝ) :
    pair (ray r m) y = (product m y : ℝ) / r := by
  simp only [pair,ray,product,Nat.cast_sum,Nat.cast_mul,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem radius_pos {D : Type*} [Fintype D] (m : D → ℕ)
    (s : unit m ∈ slice D) : 0 < radius m := by
  have a := s.1
  rw [unit,ray_square] at a
  refine (Real.sqrt_nonneg _).lt_of_ne ?_
  intro h
  rw [show radius m = 0 from h.symm] at a
  simp at a

omit [Fintype I] [Fintype J] in
theorem excess_ray (n : J → ℕ) (w : I → Orders) (r : ℝ) (i : I) :
    excess (ray r (vector n w)) i = ((w i).l - (near (w i):ℝ)) / r := by
  simp [excess,spread,ray,vector,tuple,near,add_div,sub_div]

theorem plane (e : agrees u f q) (n : J → ℕ) (w : I → Orders)
    (s : unit (vector n w) ∈ slice (Labels J I))
    (h : Intersections u f (unit (vector n w))) : PlaneNef n q w (retain I) u := by
  have r := radius_pos _ s
  refine ⟨fun i l => by simp [retain] at l,fun i => ?_,fun b y _ d g => ?_⟩
  · have a := h.exceptional i
    rw [unit,excess_ray,le_div_iff₀ r,zero_mul,sub_nonneg] at a
    exact_mod_cast a
  · have a := h.effective b y d ((e b y d).mp g)
    rw [unit,pair_ray,div_pow,div_le_iff₀ (pow_pos r 2),radius_sq,mul_comm] at a
    exact_mod_cast a

end
end EPI.Quartet.Asymptotic
