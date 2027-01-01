import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-! Compatible chart numerators are multiples of a single homogeneous polynomial.
Divisibility on one chart suffices, for any set of coordinates. -/
namespace EPI.Shared
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u v
set_option autoImplicit false

theorem common_homogeneous_numerator {σ : Type v} {K : Type u} [Field K]
    (d : ℕ) (e : σ → ℕ) (p : ∀ i, homogeneousSubmodule σ K (e i + d))
    (j : σ) (hc : ∀ i, X i ^ e i * (p j : MvPolynomial σ K) =
      X j ^ e j * (p i : MvPolynomial σ K))
    (hd : X j ^ e j ∣ (p j : MvPolynomial σ K)) :
    ∃ F : homogeneousSubmodule σ K d,
      ∀ i, (p i : MvPolynomial σ K) = X i ^ e i * (F : MvPolynomial σ K) := by
  obtain ⟨f, hf⟩ := hd
  let G := homogeneousSubmodule σ K
  let a := (X j : MvPolynomial σ K) ^ e j
  have ha : a ∈ G (e j) := by
    have hx : (X j : MvPolynomial σ K) ∈ G 1 :=
      (mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X K j)
    simpa only [Nat.nsmul_eq_mul, mul_one] using SetLike.pow_mem_graded (e j) hx
  have hr : a ≠ 0 := pow_ne_zero _ (X_ne_zero j)
  have hm : a * f ∈ G (e j + d) := hf ▸ (p j).property
  have hshift := DirectSum.coe_decompose_mul_of_left_mem_of_le G
    (b := f) (n := e j + d) ha (Nat.le_add_right _ _)
  have hfd : f ∈ G d := by
    have h : f = (DirectSum.decompose G f d : MvPolynomial σ K) := by
      apply mul_left_cancel₀ hr
      refine (DirectSum.decompose_of_mem_same G hm).symm.trans ?_
      exact hshift.trans (congrArg (fun t => a * (DirectSum.decompose G f t : MvPolynomial σ K))
        (Nat.add_sub_cancel_left (e j) d))
    rw [h]
    exact (DirectSum.decompose G f d).property
  refine ⟨⟨f, hfd⟩, fun i => mul_left_cancel₀ hr ?_⟩
  exact (hc i).symm.trans ((congrArg (X i ^ e i * ·) hf).trans (mul_left_comm _ _ _))

end EPI.Shared
