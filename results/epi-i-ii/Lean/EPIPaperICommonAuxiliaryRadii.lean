import EPIPaperICommonStripDichotomy

/-! Auxiliary estimates for angular radii 0.000002 and 0.0003. The main theorem uses the larger radii in EPIPartI. -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation
open EPI.Tail (U root_bounds floorSum)
open EPI.Tail.Middle (admissible)
open Filter Topology Module Finset
universe u
variable {D : Div} {P : Powers} {z : ℚ} {K : Type u} [Field K]
variable {v : Ten → K × K} {m : ℝ}
open EPI.Moment.Rotation.Wide

open EPI.Mixed.Effective
open EPI.Incidence.Marked
variable {j : Row} {g : Strip} {i : ℤ}
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.IntegralSpecialization

open EPI.Quartet.Criteria
variable {q : TenOrders} {d l : ℕ}

section
/-! Adjunction on the smaller closed caps without a lower bound on the mean. -/
theorem positive_norm (p : ∀ i, 0 < q i) : 0 < radius (realOrders q) := by
  rw [← (actual_scale q).1]
  exact Effective.Ten.norm_pos (fun i => by unfold signed;exact_mod_cast p i)

theorem angle_cosine (p : ∀ i, 0 < q i) :
    angle q ≤ j.rho ↔ radius (realOrders q)*j.cosine ≤ EPI.Tail.r*average q := by
  obtain ⟨a,b,c⟩ := actual_scale q
  rw [← a,← b,← c]
  exact Effective.Ten.angular (fun i => by unfold signed;exact_mod_cast p i)

theorem angle_shift (p : ∀ i, 0 < q i) (h : angle q ≤ j.rho) :
    angle (above q) ≤ j.rho := by
  rw [angle_cosine (q:=above q) (fun i => Nat.succ_pos (q i)),average_above]
  have t : j.cosine ≤ 1 := by unfold Row.cosine; linarith only [sq_nonneg j.rho]
  linarith only [(angle_cosine p).mp h,
    mul_le_mul_of_nonneg_right (radius_above q) j.cosine_pos.le,
    mul_le_mul_of_nonneg_left t root_pos.le]

theorem unscaled_cap (p : ∀ i, 0 < q i) (h : angle q ≤ j.rho) :
    RealCap j (unitOrder (realOrders q)) := by
  apply RealCap.of_distance (unit_orders (positive_norm p))
  have x := pow_le_pow_left₀ (radius_nonneg _) h 2
  rwa [radius_sq] at x

theorem MixedStrip.unscaled (s : MixedStrip j) (g : EPI.Ten.VeryGeneral v)
    (p : ∀ i, 0 < q i) (h : angle q ≤ j.rho) : EPI.Adjoint.PointNef v q :=
  point_of_direction (positive_norm p) (s.positive g (unscaled_cap p h))
end

section
/-! Only integers in the open-left adjoint interval can require a rank calculation. The right endpoint stays closed. -/
theorem MixedStrip.open_interval (s : MixedStrip j)
    (p : ∀ i, 0 < q i) (h : angle q ≤ j.rho)
    (a : ∀ d : ℕ, radius (realOrders q) < d →
      (d:ℝ)+3 ≤ radius (realOrders (above q)) → upperAt q d) (d : ℕ) :
    Formula q d := by
  obtain ⟨v,g⟩ := EPI.Ten.very_general ℝ
  refine all_of_adjacent g.inj g.minimum (s.unscaled g p h)
    (s.unscaled g (fun i => Nat.succ_pos (q i)) (angle_shift p h)) ?_ d
  intro e t u
  rcases t.eq_or_lt with l|l
  · have pe : 0 < e := by exact_mod_cast (positive_norm p).trans_eq l
    have y := (angle_cosine p).mp h
    rw [l] at y
    have z : gap q e ≤ j.rho^2/2*e := by
      rw [← signed_gap,Effective.Ten.gap_iff,Effective.Ten.projection,(actual_scale q).2.1]
      exact y
    have m := s.strip_empty pe z (order_radius_eq.mp l).ge
    exact (formula_of_empty m).1.le
  exact a e l u

theorem MixedStrip.int_norm (s : MixedStrip j)
    (p : ∀ i, 0 < q i) (h : angle q ≤ j.rho)
    (i : radius (realOrders q) = l) (d : ℕ) : Formula q d := by
  refine s.open_interval p h ?_ d
  intro e t u
  rw [i] at t
  have y : (l:ℝ) + 1 ≤ e := by
    have : l < e := by exact_mod_cast t
    exact_mod_cast this
  exfalso
  linarith only [y,u,radius_above q,i,root_bounds.2]
end

section
/-! All scales outside one computable integer test. Both endpoints and the square case are included. -/
theorem MixedStrip.integer_test (s : MixedStrip j)
    (p : ∀ i, 0 < q i) (h : angle q ≤ j.rho)
    (u : l^2 ≤ ∑ i,q i^2)
    (y : (l+4)^2 ≤ (∑ i,(q i + 1)^2) → upperAt q (l+1))
    (e : (∑ i,q i^2) < (l+1)^2) (d : ℕ) : Formula q d := by
  refine s.open_interval p h ?_ d
  intro a b c
  have k : (l:ℝ) ≤ radius (realOrders q) := by
    rw [← sq_le_sq₀ (Nat.cast_nonneg _) (radius_nonneg _),sum_square_radius]
    exact_mod_cast u
  have t : radius (realOrders q) < (l:ℝ)+1 := by
    rw [← sq_lt_sq₀ (radius_nonneg _) (by positivity),sum_square_radius]
    exact_mod_cast e
  have h₁ : l < a := by exact_mod_cast (k.trans_lt b)
  have h₂ : a < l+2 := by
    have : (a:ℝ) < l+2 := by linarith only [c,t,radius_above q,root_bounds.2]
    exact_mod_cast this
  obtain rfl : a = l+1 := by omega
  apply y
  have g := pow_le_pow_left₀ (by positivity) c 2
  rw [sum_square_radius] at g
  change (l+1+3)^2 ≤ ∑ i, above q i ^ 2
  exact_mod_cast g

theorem MixedStrip.square_window (s : MixedStrip j)
    (p : ∀ i, 0 < q i) (h : angle q ≤ j.rho)
    (u : l^2 ≤ ∑ i,q i^2) (k : (∑ i,(q i + 1)^2) < (l+4)^2) (d : ℕ) : Formula q d := by
  refine s.open_interval p h ?_ d
  intro a b c
  have t : (l:ℝ) ≤ radius (realOrders q) := by
    rw [← sq_le_sq₀ (Nat.cast_nonneg _) (radius_nonneg _),sum_square_radius]
    exact_mod_cast u
  have h₁ : l < a := by exact_mod_cast (t.trans_lt b)
  have g := pow_le_pow_left₀ (by positivity) c 2
  rw [sum_square_radius] at g
  have h₂ : (a+3)^2 ≤ (∑ i,(q i+1)^2) := by
    change (a+3)^2 ≤ ∑ i, (above q i)^2
    exact_mod_cast g
  exact False.elim (k.not_ge ((Nat.pow_le_pow_left (show l+4 ≤ a+3 by omega) 2).trans h₂))
end

section
/-! Keep the mean, norm and integral-norm conditions separate for these smaller caps. -/
/-- The two angular ranges before applying homogeneity. -/
def RangeC1 (q : TenOrders) :=
  angle q ≤ 0.000002 ∨
    (angle q ≤ 0.0003 ∧ (500000 ≤ average q ∨ 1600000 ≤ radius (realOrders q)))

def RangeB (q : TenOrders) :=
  angle q ≤ 0.000002 ∨
    (angle q ≤ 0.0003 ∧ (500000 ≤ average q ∨ 1600000 ≤ radius (realOrders q) ∨
      ∃ r : ℕ, radius (realOrders q) = r))

theorem second_cap (p : ∀ i, 0 < q i) (a : angle q ≤ 0.0003)
    (u : 500000 ≤ average q ∨ 1600000 ≤ radius (realOrders q)) : InCap .large q := by
  refine ⟨p,le_trans a (by norm_num [Row.rho]),fun _ => ?_⟩
  exact u.imp_right (fun h => le_trans (by norm_num) h)

theorem norm_implies_mean (p : ∀ i, 0 < q i) (a : angle q ≤ 0.0003)
    (u : 1600000 ≤ radius (realOrders q)) : 500000 ≤ average q :=
  ((cap_iff_pos p).mp (second_cap p a (.inr u))).2 rfl

theorem RangeC1.cap (p : ∀ i, 0 < q i) (a : RangeC1 q) : ∃ j, InCap j q := by
  rcases a with h|⟨h,k⟩
  · exact ⟨.all,p,le_trans h (by norm_num [Row.rho]),by simp⟩
  exact ⟨.large,second_cap p h k⟩

theorem c1_formula (s : ∀ j, MixedStrip j)
    (p : ∀ i, 0 < q i) (n : Varied q) (a : RangeC1 q) (d : ℕ) : Formula q d := by
  obtain ⟨j,h⟩ := a.cap p
  exact (s j).all_degrees h n d

theorem b_formula (s : ∀ j, MixedStrip j) (z : EPI.Ten.Nagata.StripUpper)
    (p : ∀ i, 0 < q i) (a : RangeB q) (d : ℕ) : Formula q d := by
  by_cases n : Varied q
  · rcases a with h|⟨h,k|k|⟨e,k⟩⟩
    · exact c1_formula s p n (.inl h) d
    · exact c1_formula s p n (.inr ⟨h,.inl k⟩) d
    · exact c1_formula s p n (.inr ⟨h,.inr k⟩) d
    exact (s .large).int_norm p (le_trans h (by norm_num [Row.rho])) k d
  exact homogeneous_formula z n d

theorem b_real [Infinite K] (s : MixedStrip .large) (g : EPI.Ten.VeryGeneral v)
    {w : Ten → ℝ} (u : ∑ i, w i^2 = 1)
    (h : ∑ i,(w i-1/EPI.Tail.r)^2 ≤ (0.0003:ℝ)^2) :
    GeometricNef.Strict g.inj 1 w :=
  GeometricNef.geometric_strict g.inj
    (s.closed_strict g (RealCap.of_distance u (h.trans (by norm_num [Row.rho]))))
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
