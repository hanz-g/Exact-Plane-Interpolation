import EPIMixedResidualIdentities
import EPI.CobleRay

/-! A height-free integral intersection test at a null ray. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail (r α β Z U ell0 floorSum)
open Filter Topology
open EPI.Incidence.Coble EPI.Incidence.Marked TwoWeights Cusp FastCurve
variable {D : Div} {P : Powers} {z : ℚ}

local notation "sqD" => EPI.Incidence.Coble.norm
variable {X Y : Div}

theorem perpendicular (h : Future X) (e : pair X Y = 0) : sqD Y ≤ 0 := by
  have g := lagrange X Y
  rw [e,mul_zero] at g
  by_contra! t
  have d := mul_pos (pow_pos h.1 2) t
  have k := mul_nonneg (sq_nonneg Y.1) h.2
  have u : 0 ≤ ∑ i, (X.1*Y.2 i-Y.1*X.2 i)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  omega

theorem reverse_cauchy (h : Future X) (p : 0 < sqD X) (Y : Div) :
    sqD X * sqD Y ≤ (pair X Y)^2 := by
  let T := (sqD X) • Y - pair X Y • X
  have e : pair X T = 0 := by
    simp only [T,sub_eq_add_neg,add_pair,neg_pair,scale_pair,EPI.Incidence.Coble.norm]
    ring
  have f := perpendicular h e
  have a : sqD T = sqD X * (sqD X * sqD Y - (pair X Y)^2) := by
    simp only [T,sub_eq_add_neg,EPI.Incidence.Coble.norm,pair_add,add_pair,pair_neg,
      neg_pair,pair_scale,scale_pair,commute Y X]
    ring
  rw [a] at f
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right f p)

theorem large_intersection (h : Future X) (g : Future Y) (b : 7500 < sqD X)
    {a k : ℤ} (s : a ≤ 50) (w : 3 ≤ k) (adj : k^2-k-2 ≤ sqD Y) :
    a*k < pair X Y := by
  have t : k^2 ≤ 3*sqD Y := by nlinarith
  have p : 0 < sqD Y := by nlinarith
  have l := reverse_cauchy h (by omega) Y
  have x : (50*k)^2 < (pair X Y)^2 := by
    nlinarith [mul_lt_mul_of_pos_right b p]
  have z := h.pairing g
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right s (by omega : 0 ≤ k))
    (by nlinarith)

end
end EPI.Mixed
