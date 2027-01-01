import EPIEllipticBinaryDiscAutomorphism

/-! The jet of a disc automorphism is determined by the jet of its image of X. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
open LinearMap Module
open scoped TensorProduct
variable {n d : ℕ} (e : PowerSeries K ≃ₐ[K] PowerSeries K)
variable {p : PowerSeries K}


theorem parameter_congr (f : PowerSeries K ≃ₐ[K] PowerSeries K)
    (h : X^d ∣ e X - f X) (x : PowerSeries K) :
    X^d ∣ e x - f x := by
  let I : Ideal (PowerSeries K) := Ideal.span {X^d}
  let r := Ideal.Quotient.mk I
  have w {b c : PowerSeries K} : r b = r c ↔ X^d ∣ b-c := by
    rw [Ideal.Quotient.eq,Ideal.mem_span_singleton]
  have u : r (e X) = r (f X) := w.mpr h
  have k (b : K) : e (C b) = f (C b) := by
    simpa only [PowerSeries.algebraMap_apply,Algebra.algebraMap_self_apply] using
      (e.commutes b).trans (f.commutes b).symm
  have g (p : Polynomial K) : r (e p) = r (f p) := by
    induction p using Polynomial.induction_on with
    | C a => rw [Polynomial.coe_C,k]
    | add p q hp hq => simp only [Polynomial.coe_add,map_add,hp,hq]
    | monomial n a _ => simp only [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X,
        Polynomial.coe_C,map_mul,map_pow,u,k]
  have a : X^d ∣ x - (trunc d x : PowerSeries K) := by
    rw [X_pow_dvd_iff]
    intro j l
    rw [map_sub,coeff_coe_trunc_of_lt l,sub_self]
  have t (s : PowerSeries K ≃ₐ[K] PowerSeries K) : r (s x) = r (s (trunc d x)) :=
    w.mpr (by rw [← map_sub];exact order_map s a)
  exact w.mp ((t e).trans ((g _).trans (t f).symm))

end
end EPI.Elliptic.Binary
