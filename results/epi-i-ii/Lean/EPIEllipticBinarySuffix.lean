import EPIEllipticBinaryContinuation

/-! Recognizing a truncated germ only requires checking the coefficients after the interpolation block. -/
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

def Suffix (s : Torus K D) (p : 0 < n)
    (q : 0 < (n:ℤ)-2*(numbers D).x) (c : RegularPeriod s n)
    (d : ℕ) (f : Polynomial (PowerSeries S)) : Prop :=
  ∀ i : Fin (n+1), ∀ j : ℕ, chartOrders D n i ≤ (j:ℤ) → j < d →
    coeff j ((continueForm s p q c f).val i) = coeff j (f.coeff i.val)

theorem Suffix.matching (z : Suffix s p q c d (aligned a u v x)) :
    Truncated d a u v x (continueForm s p q c (aligned a u v x)).val := by
  apply truncated_iff.mpr
  intro i j l
  rcases lt_or_ge (j:ℤ) (chartOrders D n i) with h|h
  · exact continue_low s p q c _ i j h
  exact z i j h l

theorem Truncated.forced (l : ((n:ℤ)+1)/2-(numbers D).x ≤ d)
    (w : y ∈ baseSpan s S n) (z : Truncated d a u v x y) :
    ⟨y,w⟩ = continueForm s p q c (aligned a u v x) := by
  apply continue_unique
  intro i k h
  exact truncated_iff.mp z i k (Int.ofNat_lt.mp (h.trans_le ((chart_orders_le D n q i).trans l)))

theorem suffix_iff (l : ((n:ℤ)+1)/2-(numbers D).x ≤ d) :
    (∃ y ∈ baseSpan s S n, Truncated d a u v x y) ↔ Suffix s p q c d (aligned a u v x) := by
  constructor
  · rintro ⟨y,w,z⟩ i j _ h
    rw [← z.forced s p q c l w]
    exact truncated_iff.mp z i j h
  intro z
  exact ⟨_,(continueForm s p q c (aligned a u v x)).property,z.matching s p q c⟩

end
end EPI.Elliptic.Binary
