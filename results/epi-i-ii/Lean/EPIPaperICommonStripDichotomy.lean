import EPIPaperICommonClosedStrict
import EPIPaperICommonPellObstructions

/-! Unscaled positivity, emptiness and the complete list of totals of integral strictly nef null classes -/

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
/-! Strict nefness and emptiness on either side of the square-zero boundary without any lower scale -/
theorem sum_square_radius (q : TenOrders) :
    radius (realOrders q)^2 = ((∑ i,q i^2:ℕ):ℝ) := by
  rw [radius_sq]
  simp only [realOrders,Nat.cast_sum,Nat.cast_pow]

theorem order_radius_iff : radius (realOrders q) ≤ d ↔ ∑ i,q i^2 ≤ d^2 := by
  rw [← sq_le_sq₀ (radius_nonneg _) (Nat.cast_nonneg d),sum_square_radius]
  exact_mod_cast Iff.rfl

theorem order_radius_eq : radius (realOrders q) = d ↔ ∑ i,q i^2 = d^2 := by
  rw [← sq_eq_sq₀ (radius_nonneg _) (Nat.cast_nonneg d),sum_square_radius]
  exact_mod_cast Iff.rfl

theorem direction_from_gap (p : 0 < d) (a : gap q d ≤ j.rho^2/2*d)
    (k : radius (realOrders q) ≤ d) :
    0 < radius (realOrders q) ∧ RealCap j (unitOrder (realOrders q)) := by
  rw [← signed_gap] at a
  have y := (Effective.Ten.gap_iff _ _ _).mp a
  have w := (mul_pos (show (0:ℝ)<d by exact_mod_cast p) j.cosine_pos).trans_le
    (y.trans (Effective.Ten.norm_ge _))
  have z := (actual_scale q).1
  rw [← z] at k
  have r := radial_mem w ((mul_le_mul_of_nonneg_right k j.cosine_pos.le).trans y)
  rw [z] at w
  refine ⟨w,?_⟩
  change RealCap j (fun i => (q i:ℝ) / radius (realOrders q))
  simpa only [z,signed,Int.cast_natCast] using r

theorem strict_rescale {w : Ten → ℝ} {x y : ℝ} (p : 0 < x) (l : x ≤ y)
    (h : EPI.Ten.Nagata.StrictlyNef v 1 w) : EPI.Ten.Nagata.StrictlyNef v y (x • w) := by
  intro A g n
  have b := mul_pos p (h g n)
  rw [pairing,one_mul] at b
  simp only [pairing,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
  linarith only [b,mul_le_mul_of_nonneg_right l
    (show (0:ℝ) ≤ A.1 by exact_mod_cast g.1)]

theorem MixedStrip.strip_strict (s : MixedStrip j) (g : EPI.Ten.VeryGeneral v)
    (p : 0 < d) (a : gap q d ≤ j.rho^2/2*d) (k : ∑ i,q i^2 ≤ d^2) :
    EPI.Ten.Nagata.StrictlyNef v d (realOrders q) := by
  have b := order_radius_iff.mpr k
  obtain ⟨r,h⟩ := direction_from_gap p a b
  have t := strict_rescale r b (s.closed_strict g h)
  have u : radius (realOrders q) • unitOrder (realOrders q) = realOrders q := by
    funext i
    exact mul_div_cancel₀ _ r.ne'
  rwa [u] at t

theorem MixedStrip.strip_curves [Infinite K] (s : MixedStrip j) (g : EPI.Ten.VeryGeneral v)
    (p : 0 < d) (a : gap q d ≤ j.rho^2/2*d) (k : ∑ i,q i^2 ≤ d^2) :
    GeometricNef.Strict g.inj d (realOrders q) :=
  GeometricNef.geometric_strict _ (s.strip_strict g p a k)

theorem MixedStrip.strip_empty (s : MixedStrip j) (p : 0 < d) (a : gap q d ≤ j.rho^2/2*d)
    (k : d^2 ≤ ∑ i,q i^2) : genericDim q (d+1) = 0 := by
  by_contra! g
  have t := pow_lt_pow_left₀ (s.strict_radius p (Nat.pos_of_ne_zero g) a)
    (radius_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [sum_square_radius] at t
  exact k.not_gt (by exact_mod_cast t)

theorem MixedStrip.strip_multiples (s : MixedStrip j) (p : 0 < d)
    (a : gap q d ≤ j.rho^2/2*d) (k : d^2 ≤ ∑ i,q i^2)
    (t : 0 < l) : genericDim (copiesOf l q) (l*d+1) = 0 := by
  refine s.strip_empty (Nat.mul_pos t p) ?_ ?_
  · rw [scale_gap,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) l)]
  simp only [copiesOf,mul_pow,← mul_sum]
  exact Nat.mul_le_mul_left _ k
end

section
/-! Exact arithmetic classification of integral strictly nef null classes in both proportional strips -/
variable {S : ℕ} [Infinite K]

structure NullSystem (g : EPI.Ten.VeryGeneral v) (q : TenOrders) (d : ℕ) : Prop where
  positive : ∀ i, 0 < q i
  isotropic : ∑ i, q i^2 = d^2
  strict : EPI.Ten.Nagata.StrictlyNef v d (realOrders q)
  curves : GeometricNef.Strict g.inj d (realOrders q)
  empty : ∀ k : ℕ, 0 < k → EPI.Ten.Sections (copiesOf k q) v (k*d) 0

theorem MixedStrip.null_system (s : MixedStrip j) (g : EPI.Ten.VeryGeneral v)
    (p : 0 < d) (a : gap q d ≤ j.rho^2/2*d) (k : ∑ i,q i^2 = d^2) :
    NullSystem g q d := by
  obtain ⟨r,h⟩ := direction_from_gap p a (order_radius_iff.mpr k.le)
  refine ⟨fun i => ?_,k,s.strip_strict g p a k.le,s.strip_curves g p a k.le,fun n l => ?_⟩
  · have f := h.coord i
    rw [unitOrder,realOrders,div_pos_iff_of_pos_right r] at f
    exact_mod_cast f
  exact g.sections ((g.minimum _ _).trans (s.strip_multiples p a k.ge l))

theorem MixedStrip.null_iff (s : MixedStrip j) (g : EPI.Ten.VeryGeneral v)
    (p : 0 < d) (a : shortfall d S ≤ j.rho^2/2*d) :
    (∃ q, (∑ i,q i) = S ∧ NullSystem g q d) ↔
      d%2 = S%2 ∧ S^2 ≤ 10*d^2 ∧ S^2+1 ≠ 10*d^2 ∧ S^2+4 ≠ 10*d^2 := by
  have b : 3*d ≤ S := by
    apply lots_of_orders
    cases j <;> norm_num [Row.rho] at a <;>
      linarith only [a,Nat.cast_nonneg (α:=ℝ) d]
  rw [← EPI.TenTotals.null_iff b]
  constructor
  · rintro ⟨q,t,u⟩
    exact ⟨q,t,u.isotropic⟩
  rintro ⟨q,t,u⟩
  exact ⟨q,t,s.null_system g p (by rwa [gap_total,t]) u⟩
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
