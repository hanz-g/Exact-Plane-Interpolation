import EPIPaperICommonCapAllDegrees

/-! An interior rounding at every real direction, including the equal center and the rim -/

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
/-! Rounding from inside while keeping a nonconstant list, even at the equal direction -/
/-- The common shift is fixed before choosing any scale. It is an auxiliary
approximation parameter only, independent of the orders tested for effectivity. -/
def Padding (j : Row) (B : ℕ) : Prop :=
  500000 ≤ (B:ℝ) ∧ ((B:ℝ)+2)*j.cosine ≤ B

theorem padding_exists (j : Row) : ∃ B : ℕ, Padding j B := by
  refine ⟨500000000000,?_⟩
  cases j <;> norm_num [Padding,Row.cosine,Row.rho]

theorem nonconstant_rounding (y : Ten → ℝ) (s : ∀ i, 0 ≤ y i) (B : ℕ) :
    ∃ q : TenOrders, Varied q ∧ (∀ i, 0 < q i) ∧
      ∀ i, y i+B ≤ (q i:ℝ) ∧ (q i:ℝ) ≤ y i+B+2 := by
  let a : TenOrders := fun i => ⌊y i⌋₊+B+1
  let u : TenOrders := fun i => if i=0 ∧ a 0=a 1 then 1 else 0
  let q : TenOrders := fun i => a i + u i
  refine ⟨q,⟨0,1,?_⟩,fun i => ?_,fun i => ?_⟩
  · simp only [q,u,one_ne_zero,false_and,↓reduceIte,true_and,add_zero]
    split <;> omega
  · unfold q a
    omega
  have z : (u i:ℝ) ≤ 1 := by unfold u;split <;> norm_num
  simp only [q,a,Nat.cast_add,Nat.cast_one]
  constructor <;> linarith only [z,Nat.cast_nonneg (α:=ℝ) (u i),Nat.floor_le (s i),
      Nat.lt_floor_add_one (y i)]
end

section
/-! Closed angular condition for a real direction and the effect of rounding on the radius -/
def RealCap (j : Row) (w : Ten → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i^2 = 1 ∧ ∑ i, (w i-1/EPI.Tail.r)^2 ≤ j.rho^2

theorem RealCap.weight (h : RealCap j w) :
    j.cosine*EPI.Tail.r ≤ ∑ i,w i := by
  have a : (∑ i,(w i-1/EPI.Tail.r)^2) =
      2 - 2*((∑ i,w i)/EPI.Tail.r) := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,h.2.1,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,← sum_mul,← mul_sum,div_pow,EPI.Tail.square]
    push_cast
    ring
  have t : j.cosine ≤ (∑ i,w i)/EPI.Tail.r := by
    unfold Row.cosine
    linarith only [a,h.2.2]
  exact (le_div_iff₀ root_pos).mp t

theorem RealCap.norm_eq (h : RealCap j w) : radius w = 1 := by
  rw [radius,h.2.1,Real.sqrt_one]

theorem RealCap.round_bound (h : RealCap j w)
    (c : ∀ i, (t:ℝ)*w i+B ≤ (q i:ℝ) ∧ (q i:ℝ) ≤ t*w i+B+2) :
    radius (realOrders q) ≤ t+((B:ℝ)+2)*EPI.Tail.r := by
  let y := (t:ℝ) • w
  have p : radius y = t := by
    rw [show y = (t:ℝ) • w from rfl,radius_smul,abs_of_nonneg (Nat.cast_nonneg _),
      h.norm_eq,mul_one]
  have a : radius (realOrders q-y) ≤ ((B:ℝ)+2)*EPI.Tail.r := by
    have y₀ := root_pos
    apply le_of_sq_le_sq _ (by positivity)
    rw [radius_sq,mul_pow,EPI.Tail.square]
    have g (i : Ten) : (realOrders q-y) i ^ 2 ≤ ((B:ℝ)+2)^2 := by
      simp only [realOrders,Pi.sub_apply,y,Pi.smul_apply,smul_eq_mul]
      apply pow_le_pow_left₀ <;> linarith only [(c i).1,(c i).2,Nat.cast_nonneg (α:=ℝ) B]
    refine (sum_le_sum (fun i _ => g i)).trans_eq ?_
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_comm]
  linarith only [p,((abs_le.mp (radius_sub (realOrders q) y)).2.trans a)]
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
