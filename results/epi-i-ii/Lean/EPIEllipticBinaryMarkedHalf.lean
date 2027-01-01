import EPIEllipticBinaryAbsoluteHalf

/-! Uniform detection for the original marked degree and twist, after any field extension. -/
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
variable [CharZero K]
variable (q : 0 < h) (p : 0 < n) (e : 2*N = n+h)
variable (L P : (PowerSeries K)ˣ)
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable {l : ℕ → ℤ}
open LinearMap Module
open scoped TensorProduct
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {D : Coble.Div} (s : Torus K D)
variable (r : 0 < (n:ℤ) - 2*(numbers D).x)

omit [CharZero K] in
theorem marked_span :
    baseSpan s S n =
      range (extendRows S (waveLinear r p (N:=(n:ℤ)-(numbers D).x) (by ring)
        (s.rho n) s.pointRoot)) := by
  rw [extended_range]
  rfl

include r p in
theorem marked_dimension :
    2 * finrank S (baseSpan s S n) = (n+1)*((n:ℤ)-2*(numbers D).x).toNat := by
  rw [marked_span p s r]
  exact extended_dimension _ _ _ _ _

include r p in
theorem marked_detection {x : Rows S n} (a : x ∈ baseSpan s S n)
    (m : ∀ j ≤ n, (((n:ℤ)-2*(numbers D).x).toNat/2:ℕ) < l j)
    (z : ∀ i : Fin (n+1), ∀ k : ℕ, (k:ℤ) < l i.val → coeff k (x i) = 0) :
    x = 0 := by
  rw [marked_span p s r] at a
  obtain ⟨u,rfl⟩ := a
  have t := extended_jets (S:=S) r p (N:=(n:ℤ)-(numbers D).x) (by ring) (s.rho n) s.pointRoot m
  have c := (mem_readJet _ _ u).mpr z
  rw [ker_eq_bot.mpr t] at c
  change u = 0 at c
  rw [c,map_zero]

end
end EPI.Elliptic.Binary
