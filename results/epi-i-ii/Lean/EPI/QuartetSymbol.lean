import EPI.QuartetLength

/-! Paper II §7, local symbol lemma and the complete dimension formula for the quartet filtration. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading
namespace Diagram
variable (v : Diagram)

theorem local_symbol (h : General a b c d) (k : ℕ) :
    symbol v.w (sites a b c d) k = v.target a b c d k :=
  (v.forecast h).exact k

theorem lower_symbol (h : General a b c d) {k : ℕ} (hk : k < v.l) :
    symbol v.w (sites a b c d) k = ⊥ := by
  rw [v.local_symbol h,target,ite_eq_left hk]

theorem target_zero (a b c d : K × K) :
    v.target a b c d v.l = v.part a b c d 0 := v.target_add a b c d 0

theorem even_symbol (h : General a b c d) (he : v.core.even = true) :
    symbol v.w (sites a b c d) v.l =
      multiple (v.G a b c d 0) (pencil a b c d v.core.b) := by
  rw [v.local_symbol h,v.target_zero a b c d,part,tailSpace,
    ite_eq_left (show 0 = 0 ∧ v.core.even = true from ⟨rfl,he⟩)]

theorem odd_symbol (h : General a b c d) (he : v.core.even = false) :
    symbol v.w (sites a b c d) v.l =
      multiple (v.G a b c d 0) (forms K v.core.h) := by
  rw [v.local_symbol h,v.target_zero a b c d,part,tailSpace,
    ite_eq_right (show ¬ (0 = 0 ∧ v.core.even = true) from by simp [he]),rest_zero]

theorem higher_symbol (h : General a b c d) {j : ℕ} (hj : 1 ≤ j) :
    symbol v.w (sites a b c d) (v.l+j) =
      multiple (v.G a b c d j) (forms K (v.l+j-v.fixedDegree j)) := by
  rw [v.local_symbol h,target_add,part,tailSpace,
    ite_eq_right (show ¬ (j = 0 ∧ v.core.even = true) from fun e => by omega)]
  rfl

theorem full_dimension (h : General a b c d) (k : ℕ) :
    planeDim v.w (sites a b c d) k + jetLength v.w = tri k + v.cost k :=
  (v.forecast h).dimension k

theorem empty (h : General a b c d) {k : ℕ} (hk : k ≤ v.l) :
    planeDim v.w (sites a b c d) k = 0 := by
  have := v.full_dimension h k
  have := v.cost_low hk
  omega

theorem critical_dimension (h : General a b c d) :
    planeDim v.w (sites a b c d) (v.l+1) + v.core.defect = v.core.h + 1 := by
  have ga := graded v.w (sites a b c d) v.l
  rw [v.empty h le_rfl,add_zero,v.local_symbol h,v.target_zero a b c d] at ga
  have e := v.part_rank h 0
  rwa [ite_eq_left (show 0 = 0 from rfl),rest_zero,ga] at e

theorem regular (h : General a b c d) {k : ℕ} (hk : v.l < k)
    (hp : v.l+v.p ≤ k) (hq : v.l+v.q ≤ k) (hr : v.l+v.r ≤ k) :
    planeExact v.w (sites a b c d) k := by
  apply (v.forecast h).regular
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk.le
  rw [cost_add,Nat.sub_eq_zero_of_le (show v.p ≤ j by omega),
    Nat.sub_eq_zero_of_le (show v.q ≤ j by omega),Nat.sub_eq_zero_of_le (show v.r ≤ j by omega),
    ite_eq_right (show j ≠ 0 by omega)]
  rfl

end Diagram

end
end EPI.Quartet
