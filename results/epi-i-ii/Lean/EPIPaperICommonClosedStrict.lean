import EPIPaperICommonRimTangency
import EPIPaperICommonNefFormAndLattice

/-! Strict nefness on both closed real caps from the unequal strip alone -/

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
/-! No effective nonpositive-square system can project into the proportional strip -/
open EPI.Tail (r)

theorem MixedStrip.center_strict (s : MixedStrip j) (h : 0 < d)
    (p : 0 < genericDim q (d+1)) : ∑ i, (q i:ℝ) < (d:ℝ)*r := by
  refine lt_of_le_of_ne (s.center p) (fun e => ?_)
  apply Tangency.irrational_root.ne_rat ((∑ i,q i:ℕ)/(d:ℚ))
  push_cast
  rw [e,mul_comm, mul_div_cancel_right₀ _ (show (d:ℝ) ≠ 0 by positivity)]

theorem MixedStrip.varied_null (s : MixedStrip j) (h : 0 < d)
    (p : 0 < genericDim q (d+1)) (sq : (d:ℝ)^2 ≤ radius (realOrders q)^2) :
    Varied q := by
  by_contra n
  have y (i : Ten) : q i = q 0 := Classical.byContradiction fun f => n ⟨i,0,f⟩
  have a := s.center_strict h p
  rw [radius_sq] at sq
  simp only [realOrders,y,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at a sq
  have t := pow_lt_pow_left₀ a (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow (d:ℝ),EPI.Tail.square] at t
  linarith only [t,sq]

theorem scale_nonempty (k : ℕ) (p : 0 < genericDim q (d+1)) :
    0 < genericDim (copiesOf k q) (k*d+1) := by
  obtain ⟨v,g⟩ := EPI.Ten.very_general ℝ
  have a : 0 < planeDim q v (d+1) := by rwa [g.minimum]
  rw [← g.minimum]
  change 0 < planeDim (fun i => k*q i) v (k*d+1)
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    EPI.PlaneProduct.product (fun _ : Fin k => q) (fun _ => d) (fun _ => a)

theorem scale_gap (k d : ℕ) (q : TenOrders) :
    gap (copiesOf k q) (k*d) = k * gap q d := by
  rw [gap,gap,sum_copies,Nat.cast_mul]
  ring

theorem MixedStrip.strict_radius (s : MixedStrip j) (h : 0 < d)
    (p : 0 < genericDim q (d+1)) (u : gap q d ≤ j.rho^2/2*d) :
    radius (realOrders q) < d := by
  by_contra! e
  have n := s.varied_null h p (pow_le_pow_left₀ (Nat.cast_nonneg d) e 2)
  let k : ℕ := 1581139
  have pk : 0 < k := by decide
  have hd : 1581139 ≤ k*d := Nat.le_mul_of_pos_right k h
  have y := scale_nonempty k p
  have z : gap (copiesOf k q) (k*d) ≤ j.rho^2/2*(k*d:ℕ) := by
    rw [scale_gap,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) k)]
  have b := s.recover (by omega) (fun _ => hd) z y
  have m : 100 ≤ ((k*d:ℕ):ℝ) := by exact_mod_cast (show 100 ≤ k*d by omega)
  exact y.ne' (thin_empty m (by
    rw [radius_copies,Nat.cast_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg k))
      (lt_add_of_pos_right _ (by norm_num)))
    b.size.2 (s.all_degrees b (n.scale pk) _).1.le)
end

section
/-! Strict positivity at every point of either closed cap from unequal orders alone -/
variable {w : Ten → ℝ}

theorem positive_coordinate (h : ∑ i, (w i-1/EPI.Tail.r)^2 ≤ j.rho^2) (i : Ten) : 0 < w i := by
  have u := (single_le_sum (f:=fun i => (w i-1/EPI.Tail.r)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans h
  have b : j.rho < 1/EPI.Tail.r := by
    rw [lt_div_iff₀ root_pos]
    cases j <;> norm_num [Row.rho] <;> linarith only [root_bounds.2]
  nlinarith only [b,j.parameters.1,u]

theorem RealCap.coord (h : RealCap j w) (i : Ten) : 0 < w i :=
  positive_coordinate h.2.2 i

theorem MixedStrip.no_null (s : MixedStrip j) (h : RealCap j w) (a : 0 < d)
    (p : 0 < genericDim q (d+1)) : (∑ i,w i*(q i:ℝ)) ≠ d := by
  intro e
  have l : (0:ℝ) < d := by exact_mod_cast a
  have k : (∑ i, w i*(signed q i:ℝ)) = d := by
    simpa only [signed,Int.cast_natCast] using e
  rcases le_total ((d:ℝ)*j.cosine) (Effective.Ten.projection (signed q)) with y|y
  · have u := (Effective.Ten.gap_iff _ _ _).mpr y
    rw [signed_gap] at u
    have t := Tangency.lower_norm h k
    rw [(actual_scale q).1] at t
    exact (pow_lt_pow_left₀ (s.strict_radius a p u) (radius_nonneg _)
        (by decide : (2:ℕ) ≠ 0)).not_ge t
  have z : 0 < Effective.Ten.total (signed q) := by
    by_contra! g
    have j (i : Ten) : q i = 0 := by
      have t := (single_le_sum (f:=signed q)
        (fun i _ => Int.natCast_nonneg _) (mem_univ i)).trans g
      unfold signed at t
      omega
    simp only [j,Nat.cast_zero,mul_zero,sum_const_zero] at e
    exact l.ne e
  exact Tangency.no_contact a z j (le_antisymm (Effective.Ten.rim_square (s.passes p))
    (Tangency.tangent h k l y))

theorem MixedStrip.strict_orders (s : MixedStrip j) (g : EPI.Ten.VeryGeneral v)
    (h : RealCap j w) (a : 0 < d) (p : 0 < planeDim q v (d+1)) :
    (∑ i,w i*(q i:ℝ)) < d :=
  lt_of_le_of_ne (s.positive g h q d p) (s.no_null h a (by rwa [← g.minimum]))

theorem MixedStrip.closed_strict (s : MixedStrip j) (g : EPI.Ten.VeryGeneral v)
    (h : RealCap j w) : EPI.Ten.Nagata.StrictlyNef v 1 w := by
  intro A f n
  rw [pairing,one_mul,sub_pos]
  have t := EPI.Ten.Nagata.effective_positive f
  rcases f.1.eq_or_lt with z|z
  · rw [← z,Int.cast_zero]
    rw [g.minimum] at t
    have b := s.center t
    rw [← z,Int.toNat_zero,Nat.cast_zero,zero_mul] at b
    have m : ∀ i, A.2 i ≤ 0 := by
      intro i
      have j := (single_le_sum (f:=fun i => (ordersOf A i:ℝ))
        (fun l _ => Nat.cast_nonneg _) (mem_univ i)).trans b
      have k : ordersOf A i ≤ 0 := by exact_mod_cast j
      unfold ordersOf at k
      omega
    apply sum_neg' (fun i _ => mul_nonpos_of_nonneg_of_nonpos (h.1 i) (by exact_mod_cast m i))
    by_contra! c
    apply n
    refine Prod.ext z.symm (funext fun i => ?_)
    have k := nonneg_of_mul_nonneg_right (c i (mem_univ _)) (h.coord i)
    exact le_antisymm (m i) (by change 0 ≤ A.2 i; exact_mod_cast k)
  · have u := s.strict_orders g h (show 0 < A.1.toNat by omega) t
    rw [← Int.cast_natCast,Int.toNat_of_nonneg f.1] at u
    refine lt_of_le_of_lt (sum_le_sum ?_) u
    intro i _
    apply mul_le_mul_of_nonneg_left _ (h.1 i)
    rw [← Int.cast_natCast,Int.cast_le]
    unfold ordersOf
    omega
end

section
/-! Strict positivity against actual integral curves on the blowup, without shrinking either radius -/
variable {w : Ten → ℝ}

theorem RealCap.of_distance (a : ∑ i, w i^2 = 1)
    (f : ∑ i, (w i-1/EPI.Tail.r)^2 ≤ j.rho^2) : RealCap j w :=
  ⟨fun i => (positive_coordinate f i).le,a,f⟩

theorem real_cap_iff : RealCap j w ↔ w ∈ closedCap equalUnit j.rho := by
  have e : radius (equalUnit-w)^2 = ∑ i,(w i-1/EPI.Tail.r)^2 := by
    rw [radius_sq]
    refine sum_congr rfl (fun i _ => ?_)
    exact sub_sq_comm (1/EPI.Tail.r) _
  change RealCap j w ↔ w ∈ fullSphere _ ∧ radius (equalUnit-w) ≤ j.rho
  rw [EPI.Quartet.Asymptotic.sphere_equiv,← sq_le_sq₀ (radius_nonneg _) j.parameters.1.le,e]
  exact ⟨fun h => h.2,fun b => RealCap.of_distance b.1 b.2⟩

theorem MixedStrip.closed_curves [Infinite K] (s : MixedStrip j)
    (g : EPI.Ten.VeryGeneral v) (h : w ∈ closedCap equalUnit j.rho) :
    GeometricNef.Strict g.inj 1 w ∧ ((1:ℝ),w) ∈ frontier (nefCone v) ∧
      1 - (∑ i,w i^2) = 0 := by
  have a := real_cap_iff.mpr h
  exact ⟨GeometricNef.geometric_strict g.inj (s.closed_strict g a),s.on_frontier g a,
    sub_eq_zero.mpr a.2.1.symm⟩

theorem MixedStrip.at_orders (s : MixedStrip j)
    (g : EPI.Ten.VeryGeneral v) (r : 0 < radius (realOrders q)) (h : angle q ≤ j.rho) :
    EPI.Ten.Nagata.StrictlyNef v 1 (unitOrder (realOrders q)) := by
  refine s.closed_strict g (RealCap.of_distance (unit_orders r) ?_)
  have x := pow_le_pow_left₀ (radius_nonneg _) h 2
  rw [radius_sq] at x
  exact x
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
