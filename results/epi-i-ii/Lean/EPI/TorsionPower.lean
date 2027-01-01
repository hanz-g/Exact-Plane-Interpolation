import EPI.TorsionShift

/-! Taking a positive power of the lifted pair multiplies the special obstruction by the derivative of that power. This preserves nonvanishing in residue characteristic zero. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

variable {p : Place S K L} {T B : Type*} [CommRing T] [Algebra K T]
    [CommRing B] [Algebra L B]

variable {R : RingLink p T B} {U V : ℕ → Submodule K T} {A C : ℕ → Submodule L B}
    {x g y : T} {u v w : B} {d n : ℕ}

theorem derivative_formula (x g y : T) (d n : ℕ) :
    derivativeSum n (x^d*g) (x^d*g) * y =
      (n+1) • ((x^d*g)^n * y) := by
  rw [derivative_same,smul_mul_assoc]

theorem power_hit {r s : B} {c : L} (h : u^d*r-s = c • w)
    (e : c ≠ 0) (t : r^(n+1) ∈ C ((n+1)*d)) (l : s^(n+1) ∈ C ((n+1)*d)) :
    Hit C u ((n+1)*d) (derivativeSum n (u^d*r) s * w) := by
  have q : Hit C u ((n+1)*d) (c • (derivativeSum n (u^d*r) s * w)) := by
    refine ⟨_,t,_,l,?_⟩
    rw [← mul_smul_comm,← h,difference,mul_pow,← pow_mul,mul_comm d]
  simpa only [inv_smul_smul₀ e] using q.scale c⁻¹

theorem Strict.obstruction_mem (h : Strict U x) (m : y ∈ U (d+d))
    (j : Shift U V (g^n) ((n+1)*d+(n+1)*d)) :
    derivativeSum n (x^d*g) (x^d*g) * y ∈ V ((n+1)*d+(n+1)*d) := by
  rw [derivative_formula,mul_pow,← pow_mul,mul_comm (x^(d*n)),mul_assoc]
  rw [← Nat.cast_smul_eq_nsmul K]
  apply Submodule.smul_mem
  apply j.forward
  apply h.mono _ (h.power (d*n) m)
  nlinarith

theorem Strict.obstruction_derivative [IsDomain T] [CharZero K] (h : Strict U x)
    (l : y ∈ U (d+d)) (o : ¬ Hit U x d y)
    (c : Shift U V (g^n) ((n+1)*d)) (p : g ≠ 0) :
    ¬ Hit V x ((n+1)*d) (derivativeSum n (x^d*g) (x^d*g) * y) := by
  rw [derivative_formula]
  rw [← Nat.cast_smul_eq_nsmul K,Nat.cast_add,Nat.cast_one]
  exact h.obstruction l o c.back p

theorem RingLink.power_lift {r s : B} (z : R.rel x u) (a : R.rel g r)
    (b : R.rel (x^d*g) s) (q : R.rel y w) (n : ℕ) :
    R.rel (derivativeSum n (x^d*g) (x^d*g) * y) (derivativeSum n (u^d*r) s * w) :=
  R.mul (R.derivative (R.mul (R.pow z d) a) b n) q

end
end EPI.Incidence.Coble.Torsion
