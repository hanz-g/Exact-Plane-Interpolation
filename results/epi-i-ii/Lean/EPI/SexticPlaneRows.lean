import EPI.SexticUnchanged

/-! The three directional orders of one impose just a single product
divisibility on the new row. Vanishing to the former order always suffices. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap EPI.Plane EPIShared.ActualAtSitesMatrix
namespace Sextic
variable {p q r : K × K} {i j n : ℕ}

open Cluster
variable [CharZero K]

theorem plain (p : K × K) (b : Bool) (n : ℕ) :
    withOrders (pair K b) p ⟨n,0,0,0⟩ f ↔ f ∈ markedIdeal p ^ n := by
  rw [withOrders]
  refine and_iff_left ?_
  simp only [Orders.cutoff,max_self,add_zero]
  intro j a e
  omega

theorem lower (p : K × K) (b : Bool) (n : ℕ) :
    withOrders (pair K b) p ⟨n,1,1,1⟩ f ↔
      f ∈ markedIdeal p ^ n ∧ three K b ∣ top n (shift p f) := by
  rw [withOrders]
  simp only [Orders.cutoff,max_self]
  have e : (Orders.mk n 1 1 1).divisor (pair K b) (n-n) = three K b := by
    simp only [Orders.divisor,Nat.sub_self,Nat.sub_zero,pow_one]
    rfl
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    rw [← e]
    exact h n le_rfl (Nat.lt_succ_self _)
  intro h j a l
  obtain rfl : j = n := by omega
  rwa [e]

omit [CharZero K] in
theorem silent (h : f ∈ markedIdeal p ^ (n+1)) :
    top n (shift p f) = 0 := by
  rw [marked_iff] at h
  apply MvPolynomial.ext
  intro d
  rw [top,coeff_homogeneousComponent]
  split
  · next e =>
      rw [degree_eq d] at e
      simpa using h (d 0) (d 1) (by omega)
  · simp

theorem accept (p : K × K) (b : Bool) (n : ℕ) (h : f ∈ markedIdeal p ^ (n+1)) :
    withOrders (pair K b) p ⟨n,1,1,1⟩ f := by
  rw [lower,silent h]
  exact ⟨Ideal.pow_le_pow_right (show n ≤ n+1 by omega) h,dvd_zero _⟩

end Sextic

end
end EPI.Quartet
