import EPIEllipticBinaryAlignedTest

/-! Interpolate once using the square set of coefficients. Every remaining coefficient is then forced. -/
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
variable {Z : Fin 2 → ℤ → LaurentSeries K}
open LinearMap Module
open scoped TensorProduct
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable {D : Coble.Div} (s : Torus K D)
variable [CharZero K]
variable (p : 0 < n) (q : 0 < (n:ℤ)-2*(numbers D).x)

variable (c : RegularPeriod s n)

variable {a u v : PowerSeries S} {x y : Rows S n} {d : ℕ}

def continueForm (s : Torus K D) (p : 0 < n)
    (q : 0 < (n:ℤ)-2*(numbers D).x) (c : RegularPeriod s n)
    (f : Polynomial (PowerSeries S)) : baseSpan s S n :=
  (chartEquiv s S p q c).symm fun i => coeff i.2.val (f.coeff i.1.val)

theorem continue_low (f : Polynomial (PowerSeries S)) (i : Fin (n+1)) (k : ℕ)
    (l : (k:ℤ) < chartOrders D n i) :
    coeff k ((continueForm s p q c f).val i) = coeff k (f.coeff i.val) := by
  let j : Index n (chartOrders D n) := ⟨i,⟨k,Int.lt_toNat.mpr l⟩⟩
  exact congrFun ((chartEquiv s S p q c).apply_symm_apply
    (fun i => coeff i.2.val (f.coeff i.1.val))) j

theorem continue_unique (f : Polynomial (PowerSeries S)) (y : baseSpan s S n)
    (h : ∀ i : Fin (n+1), ∀ k : ℕ, (k:ℤ) < chartOrders D n i →
      coeff k (y.val i) = coeff k (f.coeff i.val)) :
    y = continueForm s p q c f := by
  apply (chartEquiv s S p q c).injective
  funext j
  rw [chart_apply,chart_apply,continue_low s p q c f j.1 j.2.val (Int.lt_toNat.mp j.2.isLt)]
  exact h _ _ (Int.lt_toNat.mp j.2.isLt)

end
end EPI.Elliptic.Binary
