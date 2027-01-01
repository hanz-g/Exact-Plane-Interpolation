import EPIPaperICommonClosedRealCap

/-! From the nonconstant strip to nefness on the entire closed real cap -/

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
variable {w : Ten → ℝ} {B t : ℕ}

section
/-! Every real point on the closed cap has dominating, nonconstant integral approximants in the same cap -/
theorem RealCap.round_sum (h : RealCap j w)
    (c : ∀ i, (t:ℝ)*w i+B ≤ (q i:ℝ)) :
    t*j.cosine+B*EPI.Tail.r ≤ EPI.Tail.r*average q := by
  have l := sum_le_sum (s:=univ) (fun i _ => c i)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at l
  have a := mul_le_mul_of_nonneg_left h.weight (Nat.cast_nonneg (α:=ℝ) t)
  apply (mul_le_mul_iff_right₀ root_pos).mp
  rw [← mul_assoc,← pow_two,EPI.Tail.square]
  unfold average
  linarith only [a,l,EPI.Tail.square,
    congrArg (fun x : ℝ => B*x) EPI.Tail.square]

theorem RealCap.approx (h : RealCap j w) (a : Padding j B) (t : ℕ) :
    ∃ q : TenOrders, InCap j q ∧ Varied q ∧
      radius (realOrders q) ≤ t+((B:ℝ)+2)*EPI.Tail.r ∧ ∀ i, (t:ℝ)*w i ≤ q i := by
  obtain ⟨q,n,p,m⟩ := nonconstant_rounding (fun i => t*w i)
    (fun i => mul_nonneg (Nat.cast_nonneg t) (h.1 i)) B
  have l := h.round_bound m
  have z := h.round_sum (fun i => (m i).1)
  refine ⟨q,(cap_iff_pos p).mpr ⟨?_,?_⟩,n,l,fun i =>
    (le_add_of_nonneg_right (Nat.cast_nonneg B)).trans (m i).1⟩
  · linarith only [z,mul_le_mul_of_nonneg_right l j.cosine_pos.le,
      mul_le_mul_of_nonneg_right a.2 root_pos.le]
  intro _
  apply a.1.trans
  apply (mul_le_mul_iff_right₀ root_pos).mp
  linarith only [z,mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) j.cosine_pos.le]
end

section
/-! The mixed strip alone supplies all real nef directions including the rim and the center -/
theorem MixedStrip.positive (s : MixedStrip j) (g : EPI.Ten.VeryGeneral v)
    (h : RealCap j w) : EPI.Directional.positive v w := by
  intro m d p
  by_contra! k
  obtain ⟨B,a⟩ := padding_exists j
  obtain ⟨t,l⟩ := exists_nat_gt ((((B:ℝ)+2)*EPI.Tail.r*d)/((∑ i,w i*m i)-d))
  obtain ⟨q,c,n,u,r⟩ := h.approx a t
  have y := s.direction g c n m d p
  simp only [unitOrder,div_mul_eq_mul_div,← sum_div] at y
  have z := (div_le_iff₀ c.size.1).mp y
  have b : (t:ℝ)*(∑ i,w i*m i) ≤ (d:ℝ)*radius (realOrders q) := by
    refine le_trans ?_ z
    rw [mul_sum]
    refine sum_le_sum (fun i _ => ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (r i) (Nat.cast_nonneg _)
  have l' := (div_lt_iff₀ (sub_pos.mpr k)).mp l
  linarith only [l',b,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) d)]

theorem MixedStrip.real_nef (s : MixedStrip j) (g : EPI.Ten.VeryGeneral v)
    (h : RealCap j w) : Nef v (1:ℝ) w :=
  nef_on_ten h.1 (s.positive g h)

theorem MixedStrip.on_frontier (s : MixedStrip j) (g : EPI.Ten.VeryGeneral v)
    (h : RealCap j w) : ((1:ℝ),w) ∈ frontier (nefCone v) :=
  frontier_of_nef (s.real_nef g h) h.norm_eq

theorem MixedStrip.passes (s : MixedStrip j) (e : 0 < genericDim q (d+1)) :
    Effective.Ten.Passes j (signed q) d := by
  obtain ⟨v,g⟩ := EPI.Ten.very_general ℝ
  intro w h
  have b : RealCap j w := ⟨fun i => (h.1 i).le,h.2.1,h.2.2.le⟩
  have r := s.positive g b q d (by rwa [g.minimum])
  simpa only [signed,Int.cast_natCast,mul_comm] using r
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
