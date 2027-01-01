import EPIPaperICommonStripDichotomy
import EPIPaperICommonLastMissing

/-! The exact thresholds for integral null directions and both primitive classes at degree 7182714 -/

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
/-! Exactly which degrees contain integral null directions in either closed cap -/
open EPI.Tail (r)
variable {S : ℕ}

theorem height_iff :
    j.cosine*r*d ≤ S ↔ shortfall d S ≤ j.rho^2/2*d := by
  rw [shortfall,sub_le_comm,le_div_iff₀ root_pos,Row.cosine]
  constructor <;> intro h <;> linarith only [h]

theorem cap_orders (h : 0 < radius (realOrders q)) :
    angle q ≤ j.rho ↔ RealCap j (unitOrder (realOrders q)) := by
  rw [angle,← sq_le_sq₀ (radius_nonneg _) j.parameters.1.le,radius_sq]
  exact ⟨RealCap.of_distance (unit_orders h),fun a => a.2.2⟩

theorem null_direction (a : 0 < d) (k : ∑ i,q i^2 = d^2) :
    angle q ≤ j.rho ↔ j.cosine*r*d ≤ ∑ i,q i := by
  have t := order_radius_eq.mpr k
  have f : (0:ℝ) < d := by exact_mod_cast a
  have l := f.trans_eq t.symm
  rw [cap_orders l]
  constructor
  · intro u
    have e := u.weight
    simp only [unitOrder,realOrders,t,← sum_div,← Nat.cast_sum] at e
    exact (le_div_iff₀ f).mp e
  intro b
  exact (direction_from_gap a (by rw [gap_total];exact height_iff.mp b) t.le).2

theorem direction_iff (p : 0 < d) :
    (∃ q : TenOrders, (∑ i,q i) = S ∧ (∑ i,q i^2) = d^2 ∧ angle q ≤ j.rho) ↔
      ParityCut.Fits j d S := by
  have h (l : j.cosine*r*d ≤ S) : 3*d ≤ S := by
    apply lots_of_orders
    have a := height_iff.mp l
    cases j <;> norm_num [Row.rho] at a <;> linarith only [a,Nat.cast_nonneg (α:=ℝ) d]
  constructor
  · rintro ⟨q,rfl,k,f⟩
    have e := (null_direction p k).mp f
    exact ⟨e,(EPI.TenTotals.null_iff (h e)).mp ⟨q,rfl,k⟩⟩
  rintro ⟨l,y⟩
  obtain ⟨q,t,k⟩ := (EPI.TenTotals.null_iff (h l)).mpr y
  exact ⟨q,t,k,(null_direction p k).mpr (t.symm ▸ l)⟩

theorem every_degree (a : ParityCut.last j < d) :
    ∃ q : TenOrders, (∑ i,q i) = ParityCut.choose j d ∧ (∑ i,q i^2) = d^2 ∧ angle q ≤ j.rho :=
  (direction_iff (lt_of_le_of_lt (Nat.zero_le _) a)).mpr (ParityCut.always a)

theorem last_miss (j : Row) (q : TenOrders) (s : ∑ i,q i^2 = (ParityCut.last j)^2) :
    j.rho < angle q := by
  have p : 0 < ParityCut.last j := by cases j <;> decide
  exact lt_of_not_ge fun a => ParityCut.sharp j (∑ i,q i)
    ((direction_iff p).mp ⟨q,rfl,s,a⟩)

theorem MixedStrip.every_degree [Infinite K] (s : MixedStrip j) (g : EPI.Ten.VeryGeneral v)
    (a : ParityCut.last j < d) :
    ∃ q : TenOrders, (∑ i,q i) = ParityCut.choose j d ∧ angle q ≤ j.rho ∧ NullSystem g q d := by
  obtain ⟨q,t,k,f⟩ := Applications.every_degree a
  refine ⟨q,t,f,s.null_system g (lt_of_le_of_lt (Nat.zero_le _) a) ?_ k⟩
  rw [gap_total,t]
  exact height_iff.mp (ParityCut.band a).1
end

section
/-! The two primitive null examples in the enlarged cap and the exact list of possible totals -/
open EPI.TenTotals
namespace NullExample
variable {S : ℕ}
def oldOrders : TenOrders :=
  paired 2271374 2271374 2271373 2271373 2271374 2271374 0 0 204 86
def newOrders : TenOrders := move 22713734 2142 57 15 11

theorem original :
    (∑ i, oldOrders i) = 22713736 ∧ (∑ i,oldOrders i^2) = 7182714^2 ∧
      Nat.Coprime 7182714 (oldOrders 5) := by
  simp only [Fin.sum_univ_succ]
  decide +kernel

theorem new :
    (∑ i, newOrders i) = 22713734 ∧ (∑ i,newOrders i^2) = 7182714^2 ∧
      Nat.Coprime 7182714 (newOrders 9) := by
  simp only [Fin.sum_univ_succ]
  decide +kernel

theorem total (a : 22713734 ≤ ∑ i, q i) :
    gap q 7182714 ≤ Row.large.rho^2/2*7182714 := by
  rw [← signed_gap]
  have b : 22713734 ≤ Effective.Ten.total (signed q) := by
    unfold Effective.Ten.total signed
    exact_mod_cast a
  have u := (Effective.Ten.least_total _).mpr b
  norm_num [Row.rho] at u ⊢
  exact u

theorem only :
    (∃ q : TenOrders, (∑ i,q i) = S ∧ (∑ i,q i^2) = 7182714^2 ∧ angle q ≤ 0.000425) ↔
    S = 22713734 ∨ S = 22713736 := by
  change (∃ q : TenOrders, (∑ i,q i) = S ∧ (∑ i,q i^2) = 7182714^2 ∧
      angle q ≤ Row.large.rho) ↔ _
  rw [direction_iff (by decide : 0 < (7182714:ℕ))]
  have e : (22713733:ℝ) < Row.large.cosine*EPI.Tail.r*7182714 ∧
      Row.large.cosine*EPI.Tail.r*7182714 ≤ 22713734 := by
    norm_num [Row.cosine,Row.rho]
    constructor <;> linarith only [root_bounds.1,root_bounds.2]
  rw [ParityCut.Fits]
  push_cast
  constructor
  · rintro ⟨h,b,c,_⟩
    have l : 22713733 < S := by exact_mod_cast (e.1.trans_le h)
    have k : S < 22713737 := by
      by_contra! p
      have := (Nat.pow_le_pow_left p 2).trans c
      norm_num at this
    omega
  rintro (rfl|rfl) <;> exact ⟨by norm_num;linarith only [e.2],by decide⟩

theorem angular_cost (q : TenOrders) (a : ∑ i, q i^2 = 7182714^2) :
    7182714*(2-angle q^2) = 2*EPI.Tail.r*((∑ i,q i:ℕ):ℝ)/10 := by
  have b := order_radius_eq.mpr a
  rw [Nat.cast_ofNat] at b
  have h := (actual_scale q).1.trans b
  have t := Effective.Ten.distance (lt_of_lt_of_eq (by norm_num : (0:ℝ)<7182714) h.symm)
  rw [h,(actual_scale q).2.1,(actual_scale q).2.2,average,← Nat.cast_sum] at t
  linarith only [t]

theorem angles : angle oldOrders < 0.000044 ∧
    0.0004218 < angle newOrders ∧ angle newOrders < 0.000422 := by
  have a := angular_cost oldOrders original.2.1
  have b := angular_cost newOrders new.2.1
  rw [original.1,Nat.cast_ofNat] at a
  rw [new.1,Nat.cast_ofNat] at b
  have s : 0 ≤ angle newOrders := radius_nonneg _
  refine ⟨?_,?_,?_⟩ <;> nlinarith only [s,a,b,root_bounds.1,root_bounds.2]

theorem both [Infinite K] (s : MixedStrip .large) (g : EPI.Ten.VeryGeneral v) :
    NullSystem g oldOrders 7182714 ∧ NullSystem g newOrders 7182714 := by
  exact ⟨s.null_system g (by decide) (total (by rw [original.1];decide)) original.2.1,
    s.null_system g (by decide) (total new.1.ge) new.2.1⟩
end NullExample
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
