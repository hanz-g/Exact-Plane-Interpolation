import EPIPolynomialVectorFamilies
/-! Polynomial dependence is preserved by assembling blocks and multiplying in any commutative algebra. -/
namespace EPI.VaryingRows
noncomputable section
set_option autoImplicit false
open Module LinearMap MvPolynomial
universe u v w z
variable {K : Type u} [Field K] {ι : Type v}
variable {V : Type w} [AddCommMonoid V] [Module K V] {W : Type z} [AddCommMonoid W] [Module K W]

namespace Regular

theorem pair {f : (ι → K) → V} {g : (ι → K) → W}
    (hf : Regular f) (hg : Regular g) : Regular (fun z => (f z,g z)) := by
  simpa using add (hf.linear (LinearMap.inl K V W)) (hg.linear (LinearMap.inr K V W))

theorem pi {J : Type*} [Fintype J] {M : J → Type w} [∀ j, AddCommMonoid (M j)]
    [∀ j, Module K (M j)] {g : (ι → K) → ∀ j, M j}
    (h : ∀ j, Regular fun x => g x j) : Regular g := by
  classical
  have t := sum Finset.univ (fun i x => LinearMap.single K M i (g x i))
    (fun i => (h i).linear (LinearMap.single K M i))
  simpa only [LinearMap.single_apply,Finset.univ_sum_single] using t

variable {A : Type*} [CommRing A] [Algebra K A]
  {f g : (ι → K) → A}

theorem mul (hf : Regular f) (hg : Regular g) : Regular fun z => f z * g z := by
  induction hf with
  | fixed v => exact hg.linear (LinearMap.mulLeft K v)
  | add _ _ r s => simp only [add_mul]; exact add r s
  | scale p _ r => simp only [smul_mul_assoc]; exact scale p r

theorem pow (hf : Regular f) (n : ℕ) : Regular fun z => f z ^ n := by
  induction n with
  | zero => simp only [pow_zero]; exact fixed _
  | succ n h => simp only [pow_succ]; exact h.mul hf

theorem monomial {σ : Type*} {g : (ι → K) → K} (hg : Regular g) (m : σ →₀ ℕ) :
    Regular (fun z => MvPolynomial.monomial m (g z)) := by
  obtain ⟨p,hp⟩ := hg.apply
  simpa only [smul_monomial,hp,smul_eq_mul,mul_one] using
    scale p (fixed (MvPolynomial.monomial m (1 : K)))

end Regular

end
end EPI.VaryingRows
