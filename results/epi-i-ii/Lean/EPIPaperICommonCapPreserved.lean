import EPIPaperICommonCapSurface
import EPIPaperICommonThinDegrees

/-! Closed chordal caps are preserved by positive multiples and the adjoint shift -/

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
/-! A cosine form for positive integral orders and quantitative total mass -/
theorem cap_iff_pos (p : ∀ i, 0 < q i) :
    InCap j q ↔ radius (realOrders q)*j.cosine ≤ EPI.Tail.r*average q ∧
      (j=.large → 500000 ≤ average q) := by
  obtain ⟨e,a,b⟩ := actual_scale q
  constructor
  · intro h
    rw [← e,← a]
    exact ⟨h.cone.projection,h.cone.threshold⟩
  rintro ⟨k,m⟩
  have v (i : Ten) : 0 < signed q i := by unfold signed;exact_mod_cast p i
  exact ⟨p,by rw [← b,Effective.Ten.angular v,e,a];exact k,fun y => Or.inl (m y)⟩

theorem InCap.size (h : InCap j q) :
    0 < radius (realOrders q) ∧ 3.1*radius (realOrders q) ≤ ∑ i,(q i:ℝ) := by
  obtain ⟨e,a,_⟩ := actual_scale q
  have k := h.cone.projection
  rw [e,a,average] at k
  have y : 0 < radius (realOrders q) := e ▸ h.cone.posR
  have z : (0.999:ℝ) ≤ j.cosine := by cases j <;> norm_num [Row.cosine,Row.rho]
  have n := sum_nonneg (s:=univ) (fun i _ => Nat.cast_nonneg (α:=ℝ) (q i))
  have u := mul_le_mul_of_nonneg_left z y.le
  refine ⟨y,?_⟩
  linarith only [y,u,k,mul_le_mul_of_nonneg_right root_bounds.2.le n]

theorem InCap.copies (h : InCap j q) (t : 0 < l) : InCap j (copiesOf l q) := by
  refine ⟨fun i => Nat.mul_pos t (h.1 i),?_,fun b => Or.inl ?_⟩
  · rw [angle,direction_copies t]
    exact h.2.1
  have g := ((cap_iff_pos h.1).mp h).2 b
  have a : (1:ℝ) ≤ l := by exact_mod_cast t
  unfold average at g ⊢
  rw [sum_copies]
  exact g.trans (by rw [mul_div_assoc];exact le_mul_of_one_le_left (by linarith only [g]) a)
end

section
/-! Uniformly increasing the orders stays inside the closed cap -/
theorem average_above (q : TenOrders) : average (above q) = average q+1 := by
  simp only [average,EPI.Quartet.Criteria.above,Nat.cast_add,Nat.cast_one,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  ring

theorem radius_above (q : TenOrders) :
    radius (realOrders (above q)) ≤ radius (realOrders q)+EPI.Tail.r := by
  have h := Effective.Ten.norm_ge (signed q)
  rw [Effective.Ten.projection,(actual_scale q).2.1,(actual_scale q).1] at h
  have b := mul_le_mul_of_nonneg_right h root_pos.le
  rw [mul_right_comm,← pow_two,EPI.Tail.square] at b
  have u : radius (realOrders (above q))^2 =
      radius (realOrders q)^2+2*10*average q+10 := by
    simp only [radius_sq,realOrders,EPI.Quartet.Criteria.above,Nat.cast_add,Nat.cast_one,add_sq,average,
      sum_add_distrib,mul_one,one_pow,← mul_sum,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
    ring
  rw [← sq_le_sq₀ (radius_nonneg _) (add_nonneg (radius_nonneg _) root_pos.le)]
  linarith only [b,u,EPI.Tail.square]

theorem InCap.above_one (h : InCap j q) : InCap j (above q) := by
  refine (cap_iff_pos (q:=above q) (fun i => Nat.succ_pos (q i))).mpr ?_
  obtain ⟨g,a⟩ := (cap_iff_pos h.1).mp h
  rw [average_above]
  constructor
  · have t : j.cosine ≤ 1 := by unfold Row.cosine; linarith only [sq_nonneg j.rho]
    linarith only [g,mul_le_mul_of_nonneg_right (radius_above q) j.cosine_pos.le,
      mul_le_mul_of_nonneg_left t root_pos.le]
  exact fun k => (a k).trans (le_add_of_nonneg_right zero_le_one)
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
