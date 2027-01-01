import EPIEllipticBinaryBasisTest

/-! The comparison is unchanged by reducing both frame units modulo the common base precision. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
local notation "L₁" => PowerSeries (LaurentSeries K)
variable {Z : Fin 2 → ℤ → LaurentSeries K}
open LinearMap Module
open scoped TensorProduct
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable {D : Coble.Div} (s : Torus K D)

variable (p : 0 < n) (q : 0 < (n:ℤ)-2*(numbers D).x)

variable (c : RegularPeriod s n)

variable {a u v : PowerSeries S} {x y : Rows S n} {d : ℕ}

variable {B V : Type*} [Field B] [Algebra B S] [AddCommGroup V] [Module B V]

theorem frame_congr {a' g g' : PowerSeries S} (f z : L₁)
    (ha : X^d ∣ a-a') (hg : X^d ∣ g-g') :
    Truncated d a (extendAt S g f) (extendAt S g z) x y ↔
      Truncated d a' (extendAt S g' f) (extendAt S g' z) x y := by
  let I : Ideal (Polynomial (PowerSeries S)) := Ideal.span {Polynomial.C (X^d)}
  let r := Ideal.Quotient.mk I
  have w {b c : PowerSeries S} (l : X^d ∣ b-c) :
      r (Polynomial.C b) = r (Polynomial.C c) := by
    unfold r I
    rw [Ideal.Quotient.eq,Ideal.mem_span_singleton,← map_sub]
    exact map_dvd Polynomial.C l
  have e (t : L₁) : X^d ∣ extendAt S g t - extendAt S g' t := by
    rw [extendAt,extendAt,← sub_mul]
    exact dvd_mul_of_dvd_left hg _
  have b : r (aligned a (extendAt S g f) (extendAt S g z) x) =
      r (aligned a' (extendAt S g' f) (extendAt S g' z) x) := by
    simp only [aligned,map_mul,map_sum,map_pow,map_add,w ha,w (e f),w (e z)]
  simp only [Truncated,← Ideal.mem_span_singleton,← Ideal.Quotient.eq]
  exact iff_of_eq (congrArg (fun t => r (plain y) = t) b)

theorem reduce_unit {a : PowerSeries S} (b : 0 < d) (z : constantCoeff a ≠ 0) :
    (trunc d a).natDegree < d ∧ (trunc d a).coeff 0 ≠ 0 ∧
    X^d ∣ a - (trunc d a : PowerSeries S) := by
  refine ⟨?_,?_,?_⟩
  · cases d with
    | zero => omega
    | succ t => exact natDegree_trunc_lt a t
  · rwa [coeff_trunc,ite_eq_left b,coeff_zero_eq_constantCoeff_apply]
  rw [X_pow_dvd_iff]
  intro k h
  rw [map_sub,coeff_coe_trunc_of_lt h,sub_self]

end
end EPI.Elliptic.Binary
