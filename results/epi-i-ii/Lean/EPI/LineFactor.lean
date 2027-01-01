import EPI.LineRestriction

/-! The kernel of restriction to the affine line is the principal ideal
of its equation. A strict excess of endpoint orders forces the line. -/
namespace EPI.PlaneLine
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter BiranII
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {p q r : K × K}

open MvPolynomial

theorem parameter (h : p ≠ q) :
    ∃ s : R K, ∀ i, eqn p q ∣ X i - Polynomial.aeval s (restrict p q (X i)) := by
  let dx := q.1-p.1
  let dy := q.2-p.2
  have ex (s : R K) : X 0 - Polynomial.aeval s (restrict p q (X 0)) =
      (X 0-C p.1)-s*C dx := by
    rw [restrict_x,coord,map_add,map_mul,Polynomial.aeval_X,
      Polynomial.aeval_C,Polynomial.aeval_C,← sub_sub]
    rfl
  have ey (s : R K) : X 1 - Polynomial.aeval s (restrict p q (X 1)) =
      (X 1-C p.2)-s*C dy := by
    rw [restrict_y,coord,map_add,map_mul,Polynomial.aeval_X,
      Polynomial.aeval_C,Polynomial.aeval_C,← sub_sub]
    rfl
  by_cases z : dx = 0
  · have t : dy ≠ 0 := fun g => h (Prod.ext (sub_eq_zero.mp z).symm (sub_eq_zero.mp g).symm)
    let s : R K := C dy⁻¹ * (X 1-C p.2)
    have u : s * C dy = X 1-C p.2 := by
      unfold s
      rw [mul_right_comm,← map_mul,inv_mul_cancel₀ t,map_one,one_mul]
    refine ⟨s,?_⟩
    intro i
    fin_cases i
    · change eqn p q ∣ X 0 - Polynomial.aeval s (restrict p q (X 0))
      rw [ex,z,map_zero,mul_zero,sub_zero]
      apply ((isUnit_iff_ne_zero.mpr t).map (C (σ:=Fin 2))).dvd_mul_left.mp
      change eqn p q ∣ C dy * (X 0 - C p.1)
      have g : eqn p q = -(C dy * (X 0 - C p.1)) := by
        unfold eqn
        rw [show q.1-p.1 = 0 from z,map_zero,zero_mul,zero_sub]
      rw [g,neg_dvd]
    change eqn p q ∣ X 1 - Polynomial.aeval s (restrict p q (X 1))
    rw [ey,u,sub_self]
    exact dvd_zero _
  let s : R K := C dx⁻¹ * (X 0-C p.1)
  have u : s*C dx = X 0-C p.1 := by
    unfold s
    rw [mul_right_comm,← map_mul,inv_mul_cancel₀ z,map_one,one_mul]
  refine ⟨s,?_⟩
  intro i
  fin_cases i
  · change eqn p q ∣ X 0 - Polynomial.aeval s (restrict p q (X 0))
    rw [ex,u,sub_self]
    exact dvd_zero _
  change eqn p q ∣ X 1 - Polynomial.aeval s (restrict p q (X 1))
  rw [ey]
  apply ((isUnit_iff_ne_zero.mpr z).map (C (σ:=Fin 2))).dvd_mul_left.mp
  rw [mul_sub,show C dx*(s*C dy) = C dy*(s*C dx) by ring,u]
  exact dvd_refl _

theorem factor (h : p ≠ q) (f : R K) (z : restrict p q f = 0) : eqn p q ∣ f := by
  obtain ⟨s,hs⟩ := parameter h
  suffices eqn p q ∣ f - Polynomial.aeval s (restrict p q f) by simpa [z] using this
  clear z
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [restrict_C,Polynomial.aeval_C]
    exact dvd_zero _ |>.trans (dvd_of_eq (sub_self (C a)).symm)
  | add f g a b =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add a b
  | mul_X f i a =>
    rw [map_mul,map_mul]
    let g := Polynomial.aeval s (restrict p q f)
    let y := Polynomial.aeval s (restrict p q (X i))
    rw [show f * X i - g*y = (f-g)*X i + g*(X i-y) by ring]
    exact dvd_add (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_right (hs i) _)


section Endpoint
open Polynomial
variable {D m n : ℕ} {f : R K}

def product (K : Type*) [Field K] (m n : ℕ) : Polynomial K :=
  (Polynomial.X-Polynomial.C (0:K))^m * (Polynomial.X-Polynomial.C 1)^n

theorem product_monic (K : Type*) [Field K] (m n : ℕ) : (product K m n).Monic :=
  ((monic_X_sub_C _).pow m).mul ((monic_X_sub_C _).pow n)

theorem product_degree (K : Type*) [Field K] (m n : ℕ) :
    (product K m n).natDegree = m+n := by
  rw [product,natDegree_mul ((monic_X_sub_C _).pow _).ne_zero ((monic_X_sub_C _).pow _).ne_zero,
    natDegree_pow,natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C,mul_one,mul_one]

theorem forced (hne : p ≠ q) (a : f ∈ markedIdeal p^m) (b : f ∈ markedIdeal q^n)
    (hd : f.totalDegree < m+n) : eqn p q ∣ f := by
  apply factor hne
  by_contra z
  have u := (natDegree_le_of_dvd (show product K m n ∣ restrict p q f from endpoints a b) z).trans
    (bound p q le_rfl)
  rw [product_degree] at u
  exact hd.not_ge u

theorem critical (a : f ∈ markedIdeal p^m) (b : f ∈ markedIdeal q^n)
    (hd : f.totalDegree ≤ m+n) : ∃ c : K, restrict p q f = product K m n * Polynomial.C c := by
  obtain ⟨v,hv⟩ := (show product K m n ∣ restrict p q f from endpoints a b)
  by_cases z : v = 0
  · exact ⟨0,by rw [hv,z,map_zero]⟩
  have u := bound p q hd
  rw [hv,natDegree_mul (product_monic _ _ _).ne_zero z,product_degree] at u
  exact ⟨v.coeff 0,by rw [hv,← eq_C_of_natDegree_eq_zero (show v.natDegree=0 by omega)]⟩

end Endpoint

end
end EPI.PlaneLine
