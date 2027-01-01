import V04PointJetIdealPower

namespace PlanarI.V04.PointJet
open MvPolynomial
noncomputable section

variable {σ R : Type*} [CommRing R]

/-- A genuine parameter of the given point, with its original field coordinate. -/
def pointParameter (a : σ → R) (i : σ) : MvPolynomial σ R :=
  X i - C (a i)

theorem pointParameter_mem (a : σ → R) (i : σ) :
    pointParameter a i ∈ pointIdeal a := by
  rw [pointIdeal_eq_span_shifted]
  exact Ideal.subset_span ⟨i,rfl⟩

theorem translate_pointParameter (a : σ → R) (i : σ) :
    translate a (pointParameter a i) = X i := by
  rw [pointParameter,map_sub,translate_X,translate_C,add_sub_cancel_right]

theorem pointParameter_ne_zero [Nontrivial R] (a : σ → R) (i : σ) :
    pointParameter a i ≠ 0 := by
  intro h
  have ht : translate a (pointParameter a i) = 0 := by rw [h,map_zero]
  rw [translate_pointParameter] at ht
  exact X_ne_zero i ht

/-- Translation shows that a power of an affine coordinate parameter raises its
point-ideal order by exactly that power, with zero included in both directions. -/
theorem pointParameter_pow_mul_mem_iff (a : σ → R) (i : σ) (k n : ℕ)
    (p : MvPolynomial σ R) :
    pointParameter a i ^ k * p ∈ pointIdeal a ^ (k+n) ↔ p ∈ pointIdeal a ^ n := by
  constructor
  · intro h
    have hlow := (mem_pointIdeal_pow_iff a (k+n) _).mp h
    apply (mem_pointIdeal_pow_iff a n p).mpr
    intro e he
    have hdeg : (Finsupp.single i k + e).degree < k+n := by
      rw [map_add,Finsupp.degree_single]
      omega
    have hz := hlow _ hdeg
    rw [map_mul,map_pow,translate_pointParameter,X_pow_eq_monomial,
      coeff_monomial_mul,one_mul] at hz
    exact hz
  · intro h
    rw [pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (pointParameter_mem a i) k) h

end
end PlanarI.V04.PointJet
