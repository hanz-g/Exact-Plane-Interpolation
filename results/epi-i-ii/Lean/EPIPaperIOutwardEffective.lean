import EPIPaperIDirectionalNefCone
import EPI.CoblePieces

/-! Any ten marked points admit an outward-rounded system at
degree t+7. The constant is sharp for this rounding at t=0.
Testing these effective classes gives the Lorentz bound for
the signed numerical nef cone, without an intersection theorem. -/
namespace EPI.Directional
open BiranII EPIShared.ActualAtSitesMatrix Filter Topology
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble EPI.Quartet.Asymptotic
variable {K L : Type*} [Field K] [Field L] {P : Fin 10 → K × K}
  {m : Fin 10 → ℕ} {d : ℕ} {x w : Fin 10 → ℝ} {r : ℝ} {U : Set (Fin 10 → ℝ)}

theorem outward_effective (P : Fin 10 → K × K) (u : ∀ i, 0 ≤ w i)
    (s : (∑ i, w i ^ 2) = 1) (t : ℕ) :
    0 < planeDim (outward w t) P (t+7+1) := by
  have j : 6 * (∑ i, w i) ≤ 19 := by
    have a := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      show 6*w i ≤ 9*w i^2+1 by nlinarith [sq_nonneg (3*w i-1)])
    simpa only [Finset.sum_add_distrib,← Finset.mul_sum,s,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
      mul_one,show (9:ℝ)+10=19 by norm_num] using a
  by_contra! h
  have b := (count (Nat.eq_zero_of_le_zero h)).trans
    (global_bound u s (fun i => (outward_lt u t i).2) (fun _ => 0))
  norm_num [Finset.sum_const_zero] at b
  nlinarith only [b,mul_le_mul_of_nonneg_left j (Nat.cast_nonneg (α:=ℝ) t),
    Nat.cast_nonneg (α:=ℝ) t]

theorem plane_test (h : Nef P r x) (g : 0 < planeDim m P (d+1)) :
    (∑ i, x i*m i) ≤ r*d := by
  let A : EPI.Incidence.Coble.Div := (d,fun i => (m i:ℤ))
  have z : Effective P A := by
    refine ⟨Int.natCast_nonneg _,?_⟩
    have u : ordersOf A = m := by funext i; simp [ordersOf,A]
    simpa only [sections,u,A,Int.toNat_natCast] using PlaneProduct.pos_iff.mp g
  simpa only [pairing,A,sub_nonneg,Int.cast_natCast] using h z

theorem nef_coords (h : Nef P r x) (i : Fin 10) : 0 ≤ x i := by
  simpa [pairing,exceptional,mul_ite] using h (Effective.exceptional P i)

theorem lorentz_test (h : Nef P r x) (u : ∀ i, 0 ≤ w i) (s : (∑ i, w i ^ 2) = 1) :
    (∑ i, x i*w i) ≤ r := by
  set z := ∑ i, x i*w i
  by_contra! a
  obtain ⟨t,k⟩ := exists_nat_gt ((7*r-z)/(z-r))
  have j : ((t:ℝ)+1)*z ≤ r*((t:ℝ)+7) := by
    rw [← Nat.cast_ofNat (n:=7),← Nat.cast_add]
    refine le_trans ?_ (plane_test h (outward_effective P u s t))
    unfold z
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (outward_near u s t i).1 (nef_coords h i)
  rw [div_lt_iff₀ (sub_pos.mpr a)] at k
  linarith

theorem nef_radius (h : Nef P r x) : radius x ≤ r := by
  rcases (radius_nonneg x).eq_or_lt with z|z
  · rw [← z]
    simpa [pairing,EPI.Incidence.Coble.plane] using h (Effective.plane P)
  have l := lorentz_test h (w:=unitOrder x)
    (fun i => div_nonneg (nef_coords h i) z.le) ((sphere_equiv _).mp (unit_order_norm x z))
  simp only [unitOrder,← mul_div_assoc,← Finset.sum_div,← sq,← BiranII.radius_sq] at l
  rwa [sq,mul_div_cancel_right₀ _ z.ne'] at l

end
end EPI.Directional
