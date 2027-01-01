import EPIPaperIIsotropicCap
import BiranIIMetric
import EPI.AdjointProper

/-! The integral-norm case uses strict nefness on the closed cap of the same marked plane. It
does not assume interpolation for the given integral list. -/
namespace EPI.Directional
noncomputable section
set_option autoImplicit false
open BiranII EPIShared.ActualAtSitesMatrix EPIOneMarkedRees EPI.PolynomialJet
open EPI.Incidence.Coble EPI.Ten.Nagata EPI.Quartet.Criteria

private theorem original_above_real (m : Fin 10 → ℕ) :
    realOrders (above m) = realOrders m + (fun _ => (1 : ℝ)) := by
  funext i
  simp [realOrders,above]

private theorem original_above_radius (m : Fin 10 → ℕ) :
    radius (realOrders (above m)) ≤ radius (realOrders m) + Real.sqrt 10 := by
  rw [original_above_real]
  have h := radius_triangle (realOrders m) (fun _ => (1 : ℝ))
  have e : radius (fun _ : Fin 10 => (1 : ℝ)) = Real.sqrt 10 := by
    simp [radius]
  rwa [e] at h

private theorem original_equal_chord_sq (w : Fin 10 → ℝ) (hw : radius w = 1) :
    radius (equalUnit - w)^2 = 2 - 2 * ((∑ i, w i) / Real.sqrt 10) := by
  have hc : (∑ i, equalUnit i ^ 2) = 1 := by
    norm_num [equalUnit,div_pow,Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)]
  have hs : (∑ i, w i ^ 2) = 1 := by
    rw [← radius_sq,hw,one_pow]
  have hp : (∑ i, equalUnit i * w i) = (∑ i, w i) / Real.sqrt 10 := by
    simp only [equalUnit,one_div,← Finset.mul_sum]
    ring
  rw [radius_sq]
  calc
    _ = (∑ i, equalUnit i ^ 2) + (∑ i, w i ^ 2) - 2 * (∑ i, equalUnit i * w i) := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
    _ = _ := by rw [hc,hs,hp]; ring

private theorem original_radius_pos (m : Fin 10 → ℕ) (hm : ∀ i, 0 < m i) :
    0 < radius (realOrders m) :=
  radius_pos_one (0 : Fin 10) (show (0:ℝ) < (m 0:ℝ) by exact_mod_cast hm 0)

/-- Increasing every actual order by one stays in the same closed cap.
This uses the normalized sum, not any interpolation rank assertion. -/
theorem actual_integral_norm_above_cap (m : Fin 10 → ℕ) (hm : ∀ i, 0 < m i)
    {ρ : ℝ} (h : unitOrder (realOrders m) ∈ closedCap equalUnit ρ) :
    unitOrder (realOrders (above m)) ∈ closedCap equalUnit ρ := by
  let r := radius (realOrders m)
  let r' := radius (realOrders (above m))
  let S := ∑ i, realOrders m i
  have hr : 0 < r := original_radius_pos m hm
  have hr' : 0 < r' := original_radius_pos (above m) (fun i => Nat.succ_pos (m i))
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Nat.cast_nonneg (m i)
  have hC : S ≤ Real.sqrt 10 * r := by
    simpa using BiranII.sum_le_radius m
  have hD : r' ≤ r + Real.sqrt 10 := original_above_radius m
  have hT : S * Real.sqrt 10 ≤ 10 * r := calc
    _ ≤ (Real.sqrt 10 * r) * Real.sqrt 10 :=
      mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)
    _ = (Real.sqrt 10)^2 * r := by ring
    _ = _ := by rw [Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)]
  have hMono : S / r ≤ (S+10) / r' := by
    rw [div_le_div_iff₀ hr hr']
    calc
      S*r' ≤ S*(r+Real.sqrt 10) := mul_le_mul_of_nonneg_left hD hS
      _ = S*r + S*Real.sqrt 10 := by ring
      _ ≤ S*r + 10*r := by
        simpa only [add_comm (S*r)] using add_le_add_left hT (S*r)
      _ = (S+10)*r := by ring
  have hShift : (∑ i, realOrders (above m) i) = S+10 := by
    rw [original_above_real]
    simp [S,Pi.add_apply,Finset.sum_add_distrib]
  have hSum : (∑ i, unitOrder (realOrders m) i) ≤
      ∑ i, unitOrder (realOrders (above m)) i := by
    simp only [unitOrder,← Finset.sum_div]
    rw [hShift]
    exact hMono
  have hU := unit_order_norm (realOrders m) hr
  have hU' := unit_order_norm (realOrders (above m)) hr'
  have hChord : radius (equalUnit-unitOrder (realOrders (above m)))^2 ≤
      radius (equalUnit-unitOrder (realOrders m))^2 := by
    rw [original_equal_chord_sq _ hU',original_equal_chord_sq _ hU]
    linarith only [div_le_div_of_nonneg_right hSum (Real.sqrt_nonneg 10)]
  exact ⟨hU',(le_of_sq_le_sq hChord (radius_nonneg _)).trans h.2⟩

variable {K : Type*} [Field K] {p : Fin 10 → K × K}

/-- The actual signed nef pairing implies the ordinary-point hypothesis
of the existing native adjoint theorem. No upper-degree rank is assumed. -/
private theorem original_point_nef (m : Fin 10 → ℕ) (hr : 0 < radius (realOrders m))
    (h : Nef p 1 (unitOrder (realOrders m))) : EPI.Adjoint.PointNef p m := by
  intro f hf a ha
  have g : 0 < planeDim a p (f.totalDegree+1) := PlaneProduct.pos_iff.mpr
    ⟨f,(mem_system _ _ _ _).mpr ⟨le_rfl,ha⟩,hf⟩
  have e := plane_test h g
  have q : (product m a : ℝ)/radius (realOrders m) ≤ (f.totalDegree : ℝ) := by
    simpa only [unitOrder,realOrders,div_mul_eq_mul_div,← Finset.sum_div,
      product,Nat.cast_sum,Nat.cast_mul,one_mul] using e
  rw [div_le_iff₀ hr] at q
  have qr : (product m a : ℝ) ≤ radius (realOrders m)*(f.totalDegree:ℝ) :=
    q.trans_eq (mul_comm _ _)
  have b := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (product m a)) qr 2
  rw [mul_pow,radius_sq] at b
  change (product m a : ℝ)^2 ≤ (∑ i, (m i:ℝ)^2)*(f.totalDegree:ℝ)^2 at b
  unfold normSq
  exact_mod_cast b

private theorem original_strict_empty (m : Fin 10 → ℕ) (hm : ∀ i, 0 < m i)
    (h : StrictlyNef p 1 (unitOrder (realOrders m))) {d : ℕ}
    (hd : (d:ℝ) ≤ radius (realOrders m)) : planeDim m p (d+1) = 0 := by
  by_contra he
  let A : Div := (d,fun i => (m i:ℤ))
  have ha : Effective p A := by
    refine ⟨Int.natCast_nonneg _,?_⟩
    have u : ordersOf A = m := funext fun i => by simp [ordersOf,A]
    simpa only [sections,u,A,Int.toNat_natCast] using PlaneProduct.pos_iff.mp (Nat.pos_of_ne_zero he)
  have hn : A ≠ 0 := by
    intro z
    have hz := congrArg (fun B : Div => B.2 0) z
    change (m 0:ℤ) = 0 at hz
    exact (hm 0).ne' (by exact_mod_cast hz)
  have e : (∑ i, unitOrder (realOrders m) i * (m i:ℝ)) = radius (realOrders m) := by
    change (∑ i, (realOrders m i / radius (realOrders m)) * realOrders m i) = _
    simp only [div_mul_eq_mul_div,← Finset.sum_div,← sq]
    rw [← radius_sq,sq,mul_div_cancel_right₀ _ (original_radius_pos m hm).ne']
  have t := h ha hn
  simp only [pairing,A,one_mul,Int.cast_natCast,sub_pos] at t
  rw [e] at t
  exact (not_lt_of_ge hd) t

/-- Integral-norm all-scale case of Theorem B. Strict nefness of the
real cap is the only geometric hypothesis in addition to injective
marking over an infinite field. Both degree ranges retain the same
polynomial system on exactly those marks and orders. -/
theorem actual_integral_norm_cap_all_degrees [Infinite K]
    (i : Function.Injective p) {ρ : ℝ}
    (cap : ∀ w ∈ closedCap equalUnit ρ, StrictlyNef p 1 w)
    (m : Fin 10 → ℕ) (hm : ∀ i, 0 < m i)
    (R : ℕ) (hR : radius (realOrders m) = (R:ℝ))
    (hu : unitOrder (realOrders m) ∈ closedCap equalUnit ρ) (d : ℕ) :
    planeDim m p (d+1) = tri (d+1) - jetLength m ∧
      (d ≤ R → planeDim m p (d+1) = 0) ∧
      (R < d → planeDim m p (d+1) + jetLength m = tri (d+1)) := by
  have low (hd : d ≤ R) : planeDim m p (d+1) = 0 := by
    apply original_strict_empty m hm (cap _ hu)
    rw [hR]
    exact_mod_cast hd
  have high (hd : R < d) : planeDim m p (d+1) + jetLength m = tri (d+1) := by
    have hcap' := actual_integral_norm_above_cap m hm hu
    have hpos := original_radius_pos (above m) (fun i => Nat.succ_pos (m i))
    have hn := original_point_nef (above m) hpos (cap _ hcap').nef
    have hT : Real.sqrt 10 < 4 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num),Real.sqrt_nonneg 10]
    have hr : radius (realOrders (above m)) < (d:ℝ)+3 := by
      have hB := original_above_radius m
      have hD : (R:ℝ)+1 ≤ (d:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hd)
      linarith only [hR,hB,hT,hD]
    have hSq : normSq (above m) < (d+3)^2 := by
      have h := pow_lt_pow_left₀ hr (radius_nonneg _) (by decide : 2 ≠ 0)
      rw [radius_sq] at h
      change (∑ i, (above m i:ℝ)^2) < ((d:ℝ)+3)^2 at h
      unfold normSq
      exact_mod_cast h
    exact EPI.Adjoint.proper_high p m i hn hSq
  refine ⟨?_,low,high⟩
  by_cases hd : d ≤ R
  · have h := space_lower m p (d+1)
    rw [low hd] at h ⊢
    omega
  · have h := high (Nat.lt_of_not_ge hd)
    omega

end
end EPI.Directional
