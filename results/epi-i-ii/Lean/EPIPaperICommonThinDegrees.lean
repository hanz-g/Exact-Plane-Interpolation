import EPIPaperICommonThinRecurrence
import EPIPaperICriticalSequences
import EPI.AdjointProperBound

/-! A thin strip along multiples gives nef tests and exactness away from the strip -/

namespace EPI.Directional
noncomputable section
set_option autoImplicit false
open BiranII EPIShared.ActualAtSitesMatrix EPI.Quartet.Criteria
open EPI.PolynomialJet EPIOneMarkedRees
open Finset
variable {ι : Type*} [Fintype ι] {K : Type*} [Field K] {P : ι → K × K}
  {q : ι → ℕ} {d j : ℕ}

section
/-! Euclidean length, unit direction and jet cost of a scaled order vector -/
omit [Fintype ι] in
def copiesOf (j : ℕ) (q : ι → ℕ) : ι → ℕ := fun i => j*q i

theorem radius_order (q : ι → ℕ) : radius (realOrders q)^2 = (normSq q:ℝ) := by
  rw [← EPI.Quartet.Asymptotic.euclidean,EPI.Quartet.Asymptotic.radius_sq]

theorem sum_copies (j : ℕ) (q : ι → ℕ) :
    (∑ i, (copiesOf j q i:ℝ)) = j * ∑ i,(q i:ℝ) := by
  rw [mul_sum]
  exact sum_congr rfl fun i _ => Nat.cast_mul _ _

theorem radius_copies (j : ℕ) (q : ι → ℕ) :
    radius (realOrders (copiesOf j q)) = j*radius (realOrders q) := by
  apply (sq_eq_sq₀ (radius_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (radius_nonneg _))).mp
  simp only [radius_sq,realOrders,copiesOf,Nat.cast_mul,mul_pow,← mul_sum]

theorem direction_copies (h : 0 < j) (q : ι → ℕ) :
    unitOrder (realOrders (copiesOf j q)) = unitOrder (realOrders q) := by
  funext i
  simp only [unitOrder,radius_copies,realOrders,copiesOf,Nat.cast_mul]
  exact mul_div_mul_left _ _ (by positivity : (j:ℝ) ≠ 0)

theorem unit_orders (h : 0 < radius (realOrders q)) :
    ∑ i, unitOrder (realOrders q) i ^ 2 = 1 := by
  simp only [unitOrder,div_pow,← sum_div,← radius_sq]
  exact div_self (by positivity)

theorem cost_order (q : ι → ℕ) :
    2*(jetLength q : ℝ) = radius (realOrders q)^2 + ∑ i, (q i:ℝ) := by
  rw [radius_order]
  have h : (2:ℕ)*jetLength q = normSq q + ∑ i,q i := by
    simp only [jet_double,normSq,mul_add,mul_one,← pow_two,sum_add_distrib]
  exact_mod_cast h
end

section
/-! A thin strip of width 0.01 already gives empty systems at unbounded degree -/
theorem thin_empty (a : 100 ≤ (d:ℝ)) (u : (d:ℝ) < radius (realOrders q) + 0.01)
    (s : 3.1*radius (realOrders q) ≤ ∑ i,(q i:ℝ)) (g : upperAt q d) :
    genericDim q (d+1) = 0 := by
  have y := strip_negative a u s
  rw [← cost_order] at y
  have t : 2*tri (d+1) < 2*jetLength q := by
    rw [tri_double]
    exact_mod_cast (show ((d:ℝ)+1)*(d+1+1)<2*(jetLength q:ℝ) by linarith only [y])
  unfold upperAt at g
  omega

def NearCopies (q : ι → ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → ∀ d : ℕ, 100 ≤ (d:ℝ) → (j:ℝ)*radius (realOrders q) ≤ d →
    (d:ℝ) < j*radius (realOrders q)+0.01 → upperAt (copiesOf j q) d

theorem unbounded_empty (p : 0 < radius (realOrders q))
    (s : 3.1*radius (realOrders q) ≤ ∑ i,(q i:ℝ)) (g : NearCopies q) (M : ℕ) :
    ∃ j d : ℕ, M ≤ d ∧ (j:ℝ)*radius (realOrders q) ≤ d ∧
      genericDim (copiesOf j q) (d+1) = 0 := by
  obtain ⟨j,d,h,v,l,u⟩ := strip_multiples p (by norm_num : (0:ℝ)<0.01) (max M 100)
  obtain ⟨v,w⟩ := max_le_iff.mp v
  have a : 100 ≤ (d:ℝ) := by exact_mod_cast w
  refine ⟨j,d,v,l,thin_empty a (by rwa [radius_copies]) ?_ (g j h d a l u)⟩
  rw [radius_copies,sum_copies]
  linarith only [mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α:=ℝ) j)]
end

section
/-! Unbounded exact multiples imply nefness using outward rounded orders -/
theorem thin_positive (v : ∀ a D, planeDim a P D = genericDim a D)
    (p : 0 < radius (realOrders q))
    (s : 3.1*radius (realOrders q) ≤ ∑ i,(q i:ℝ)) (g : NearCopies q) :
    positive P (unitOrder (realOrders q)) := by
  have n : ∀ i, 0 ≤ unitOrder (realOrders q) i := fun i =>
    div_nonneg (Nat.cast_nonneg _) p.le
  apply positive_of_tests n (unit_orders p)
  intro M
  obtain ⟨j,d,h,l,z⟩ := unbounded_empty p s g M
  have b : copiesOf j q ≤ outward (unitOrder (realOrders q)) d := by
    intro i
    have u : (copiesOf j q i:ℝ) ≤ (d:ℝ)*unitOrder (realOrders q) i := by
      simp only [copiesOf,Nat.cast_mul,unitOrder,realOrders]
      rw [← mul_div_assoc, le_div_iff₀ p]
      linarith only [mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) (q i))]
    exact Nat.cast_le (α:=ℝ) |>.mp
      ((le_add_of_le_of_nonneg u zero_le_one).trans (outward_lt n d i).1.le)
  have a := planeDim_anti (d+1) P b
  rw [v _ _,v _ _,z] at a
  exact ⟨d,h,by rw [v];exact Nat.eq_zero_of_le_zero a⟩

theorem point_of_direction (p : 0 < radius (realOrders q))
    (a : positive P (unitOrder (realOrders q))) : EPI.Adjoint.PointNef P q := by
  intro f h b k
  have t : 0 < planeDim b P (f.totalDegree+1) := PlaneProduct.pos_iff.mpr
    ⟨f,(mem_system _ _ _ _).mpr ⟨le_rfl,k⟩,h⟩
  have v := a b _ t
  simp only [unitOrder,realOrders,div_mul_eq_mul_div,← sum_div] at v
  have r := pow_le_pow_left₀ (by positivity) ((div_le_iff₀ p).mp v) 2
  rw [mul_pow,radius_order,mul_comm ((f.totalDegree:ℝ)^2)] at r
  unfold product
  exact_mod_cast r
end

section
/-! Two directions and one closed interval suffice for every degree -/
theorem all_of_adjacent [Infinite K] (i : Function.Injective P)
    (v : ∀ a D, planeDim a P D = genericDim a D)
    (a : EPI.Adjoint.PointNef P q) (b : EPI.Adjoint.PointNef P (above q))
    (h : ∀ d : ℕ, radius (realOrders q) ≤ d →
      (d:ℝ)+3 ≤ radius (realOrders (above q)) → upperAt q d) (d : ℕ) :
    genericDim q (d+1) = tri (d+1) - jetLength q ∧ PrimeTest q (d+1) := by
  have z : upperAt q d := by
    rcases lt_or_ge (d:ℝ) (radius (realOrders q)) with l|l
    · unfold upperAt
      rw [← v]
      by_contra! w
      have k := EPI.Adjoint.proper_low P q a (lt_of_le_of_lt (Nat.zero_le _) w)
      have t := pow_lt_pow_left₀ l (Nat.cast_nonneg d) (by decide : (2:ℕ)≠0)
      rw [radius_order] at t
      exact k.not_gt (by exact_mod_cast t)
    rcases le_or_gt ((d:ℝ)+3) (radius (realOrders (above q))) with u|u
    · exact h d l u
    have t := pow_lt_pow_left₀ u (radius_nonneg _) (by decide : (2:ℕ)≠0)
    rw [radius_order] at t
    have w : normSq (above q) < (d+3)^2 := by exact_mod_cast t
    have y := EPI.Adjoint.proper_high P q i b w
    rw [v] at y
    unfold upperAt
    omega
  have y := le_antisymm z (expected_le _ _)
  exact ⟨y,(genericDim_eq_iff _ _).mp y⟩
end

end
end EPI.Directional
