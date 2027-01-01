import EPIMixedRayLimit
import EPIMixedOnDivisors

/-! The sign of the Euler characteristic decides the actual plane system in both cases of I §4.4. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail (r α β Z U ell0 floorSum)
open Filter Topology
open EPI.Incidence.Coble EPI.Incidence.Marked TwoWeights Cusp FastCurve
variable {D : Div} {P : Powers} {z : ℚ}

variable {ι : Type*} {l : Filter ι} {q : ι → Div} {m : ι → ℝ}
  {d : ℝ} {w : Ten → ℝ} {a : ι → ℤ} {u : ℝ}

open Module
variable {K : Type*} [Field K] {v : Ten → K × K} {Q : Div}

def Correct (v : Ten → K × K) (Q : Div) : Prop :=
  (finrank K (sections v Q):ℤ) = max 0 (euler Q)

theorem SurfaceTest.correct [IsAlgClosed K] (s : SurfaceTest v)
    (b : Nonnegative Q) (d : 1662 < Q.1) (lo : 2 ≤ Kdot Q) (hi : Kdot Q ≤ 49)
    (large : 3750 < |euler Q|) (small : 101*pair Q ray < |euler Q|) :
    Correct v Q := by
  unfold Correct
  rcases le_total 0 (euler Q) with h|h
  · rw [abs_of_nonneg h] at large small
    rw [max_eq_right h]
    exact s.surplus b lo hi d large small.le
  · rw [abs_of_nonpos h] at large
    rw [max_eq_left h,s.empty lo hi (by omega) (by omega),Nat.cast_zero]

theorem RayLimit.expected [IsAlgClosed K] (g : RayLimit l q m) (s : SurfaceTest v)
    {c : ℝ} (p : 0 < c) :
    ∀ᶠ i in l, Gap (q i) (m i) c → Correct v (q i) := by
  have a := mul_pos p ell_pos
  have x := (Along.grows g).const_mul_atTop a
  have y := g.inter.const_mul 101
  rw [mul_zero] at y
  filter_upwards [g.size,x.eventually (eventually_gt_atTop 3750),
    y.eventually_lt_const a,(Along.grows g).eventually (eventually_gt_atTop 0)]
    with i b d t u
  rintro ⟨⟨lo,hi⟩,e⟩
  apply s.correct b.1 b.2 lo hi
  · exact_mod_cast d.trans e
  · rw [← mul_div_assoc,div_lt_iff₀ u] at t
    exact_mod_cast t.trans e

end
end EPI.Mixed
