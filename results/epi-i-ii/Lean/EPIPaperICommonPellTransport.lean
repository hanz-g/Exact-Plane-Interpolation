import EPIPaperICommonPellReflection

/-! Exact sections of every fourth and later lift, and an explicit threshold for the third -/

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
/-! All iterates keep the expected index and variance while the sum increases -/
variable {S T : ℕ}

open EPI.TenTotals
namespace Orbit
variable {p : ℕ × TenOrders} {n : ℕ}

def step (p : ℕ × TenOrders) : ℕ × TenOrders :=
  (nextD p.1 (totalQ p.2),liftQ p.1 p.2)

def run (p : ℕ × TenOrders) : ℕ → ℕ × TenOrders
  | 0 => p
  | n+1 => step (run p n)

def weight (p : ℕ × TenOrders) (n : ℕ) := totalQ (run p n).2

theorem start (p : ℕ × TenOrders) : weight p 0 = totalQ p.2 := rfl

theorem sum_step (p : ℕ × TenOrders) (n : ℕ) :
    weight p (n+1) = nextS (run p n).1 (weight p n) := lift_sum _ _

theorem degree_step (p : ℕ × TenOrders) (n : ℕ) :
    (run p (n+1)).1 = nextD (run p n).1 (weight p n) := rfl

theorem positive (p : ℕ × TenOrders) (e : 0 < n) : ∀ i, 0 < (run p n).2 i := by
  cases n with
  | zero => omega
  | succ k => exact lift_pos _ _

theorem increasing (p : ℕ × TenOrders) : StrictMono (weight p) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [sum_step,nextS]
  omega

theorem invariant (p : ℕ × TenOrders) (n : ℕ) :
    expectedIndex (run p n).1 (run p n).2 = expectedIndex p.1 p.2 ∧
    variance (run p n).2 = variance p.2 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => exact ⟨(lift_index _ _).trans ih.1,(lift_variance _ _).trans ih.2⟩

theorem varied (v : Varied p.2) (n : ℕ) : Varied (run p n).2 := by
  induction n with
  | zero => exact v
  | succ k ih => exact lift_varied _ ih

end Orbit
end

section
/-! Uniform entry after four steps, or three with the explicit total cutoff -/
variable {S T : ℕ}

open EPI.TenTotals
namespace Orbit
variable {p : ℕ × TenOrders} {n : ℕ}

theorem third (p : ℕ × TenOrders) :
    weight p 3 = 86580*p.1+27379*totalQ p.2+266760 := by
  have o : (run p 0).1 = p.1 := rfl
  rw [sum_step p 2,degree_step p 1,sum_step p 1,degree_step p 0,sum_step p 0,start,o]
  unfold nextS nextD
  ring

theorem fourth (p : ℕ × TenOrders) :
    weight p 4 = 3287760*p.1+1039681*totalQ p.2+10130040 := by
  have o : (run p 0).1 = p.1 := rfl
  rw [sum_step p 3,third,degree_step p 2,degree_step p 1,sum_step p 1,degree_step p 0,sum_step p 0,start,o]
  unfold nextS nextD
  ring

theorem angle_bound (e : 0 < n) {ρ : ℝ}
    (h : 3*(totalQ p.2:ℝ) ≤ (weight p n:ℝ)*ρ) :
    angle (run p n).2 ≤ ρ := by
  have t : (0:ℝ) < weight p n := by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) (increasing p e)
  exact (mul_le_mul_iff_right₀ t).mp
    ((angle_product (positive p e) (invariant p n).2).trans h)

theorem fourth_angle (h : 4 ≤ n) (p : ℕ × TenOrders) :
    angle (run p n).2 ≤ 0.000002886 := by
  apply angle_bound (by omega)
  have t := (increasing p).monotone h
  rw [fourth] at t
  have m : 1039681*(totalQ p.2:ℝ) ≤ weight p n := by
    exact_mod_cast (show 1039681*totalQ p.2 ≤ weight p n by omega)
  linarith only [m,Nat.cast_nonneg (α:=ℝ) (totalQ p.2)]

theorem third_angle (h : 3 ≤ n) (p : ℕ × TenOrders) :
    angle (run p n).2 ≤ 0.00010958 := by
  apply angle_bound (by omega)
  have t := (increasing p).monotone h
  rw [third] at t
  have m : 27379*(totalQ p.2:ℝ) ≤ weight p n := by
    exact_mod_cast (show 27379*totalQ p.2 ≤ weight p n by omega)
  linarith only [m,Nat.cast_nonneg (α:=ℝ) (totalQ p.2)]

end Orbit
end

section
/-! Expected sections of the transformed system are read from the original Euler index -/
variable {S T : ℕ}

open EPI.TenTotals
namespace Orbit
variable {p : ℕ × TenOrders} {n : ℕ}

theorem cap_four (h : 4 ≤ n) (p : ℕ × TenOrders) : InCap .all (run p n).2 :=
  ⟨positive p (by omega),(fourth_angle h p).trans (by norm_num [Row.rho]),by simp⟩

theorem cap_three (h : 3 ≤ n) (c : 5000000 ≤ weight p 3) :
    InCap .large (run p n).2 := by
  refine ⟨positive p (by omega),(third_angle h p).trans (by norm_num [Row.rho]),fun _ => Or.inl ?_⟩
  have t : 5000000 ≤ totalQ (run p n).2 := c.trans ((increasing p).monotone h)
  rw [average_total]
  linarith only [show (5000000:ℝ) ≤ totalQ (run p n).2 by exact_mod_cast t]

theorem enough (h : 173 ≤ 3*p.1+totalQ p.2) : 5000000 ≤ weight p 3 := by
  rw [third]
  omega

def Readout (p : ℕ × TenOrders) (n : ℕ) : Prop :=
  let y := run p n
  Formula y.2 y.1 ∧ ∀ {K : Type u} [Field K] {v : Ten → K × K}, EPI.Ten.VeryGeneral v →
    EPI.Ten.Sections y.2 v y.1 (expectedIndex p.1 p.2).toNat ∧
      (expectedIndex p.1 p.2 = 0 → Function.Bijective (atSites y.2 v (y.1+1)))

theorem of_formula (f : Formula (run p n).2 (run p n).1) : Readout.{u} p n := by
  refine ⟨f,?_⟩
  intro L _ v g
  have a := (invariant p n).1
  rw [← a,expectedIndex]
  constructor
  · convert f.sections g using 1
    omega
  intro y
  exact bijective_of_square ((g.minimum _ _).trans f.1) (by omega)

theorem four_mixed (s : MixedStrip .all) (h : 4 ≤ n) (v : Varied p.2) : Readout.{u} p n :=
  of_formula (s.all_degrees (cap_four h p) (varied v n) _)

theorem four (s : MixedStrip .all) (y : EPI.Ten.Nagata.StripUpper) (h : 4 ≤ n)
    (p : ℕ × TenOrders) : Readout.{u} p n :=
  of_formula (s.complete (EPI.Ten.Nagata.strip_iff_all.mp y) (cap_four h p) _)

theorem three_mixed (s : MixedStrip .large) (h : 3 ≤ n) (v : Varied p.2)
    (c : 5000000 ≤ weight p 3) : Readout.{u} p n :=
  of_formula (s.all_degrees (cap_three h c) (varied v n) _)

theorem three (s : MixedStrip .large) (y : EPI.Ten.Nagata.StripUpper) (h : 3 ≤ n)
    (c : 5000000 ≤ weight p 3) : Readout.{u} p n :=
  of_formula (s.complete (EPI.Ten.Nagata.strip_iff_all.mp y) (cap_three h c) _)

end Orbit
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
