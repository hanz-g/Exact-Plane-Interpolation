import EPIEllipticBinaryMarkedPeriod

/-! A sharp uniform truncation on the original ten equal multiplicities, including both central degrees. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "L₀" => LaurentSeries K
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

def markedJets (s : Torus K D) (S : Type*) [Field S] [Algebra L₀ S] (m : ℕ)
    (p : 0 < n) (q : 0 < (n:ℤ)-2*(numbers D).x) :
    (S ⊗[L₀] ↥(univariate s n)) →ₗ[S] (Index n (fun _ => (m:ℤ)) → S) :=
  readJet (S:=S) (n:=n) (fun _ => (m:ℤ)) (extendRows S
    (waveLinear q p (N:=(n:ℤ)-(numbers D).x) (by ring) (s.rho n) s.pointRoot))

theorem marked_iff (m : ℕ)
    (z : (n:ℤ)-2*(numbers D).x = 2*m → s.base (scalar D n s.label) ^ 2 ≠ 1) :
    Function.Injective (markedJets s S m p q) ↔ (n:ℤ)-2*(numbers D).x ≤ 2*m := by
  apply rectangle_iff
  intro h
  rw [period_square s n]
  exact z h

theorem marked_bijective (m : ℕ)
    (r : (n:ℤ)-2*(numbers D).x = 2*m) (z : s.base (scalar D n s.label) ^ 2 ≠ 1) :
    Function.Bijective (markedJets s S m p q) := by
  have t := (marked_iff (S:=S) s p q m (fun _ => z)).mpr r.le
  refine ⟨t,range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩
  rw [← (LinearEquiv.ofInjective _ t).finrank_eq,finrank_baseChange,
    finrank_pi,rectangle_card]
  have a := (base_dimension q (n:=n) (N:=(n:ℤ)-(numbers D).x)
    (by ring) (point (s.rho n))).2
  rw [show ((n:ℤ)-2*(numbers D).x).toNat = 2*m by omega,
    ← mul_assoc,mul_comm (n+1) 2,mul_assoc] at a
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) a

theorem equal_iff (m : ℕ) (M : ℤ) (u : ∀ i, D.2 i = M)
    (a : D.1+4*(numbers D).x-3*M ≠ 2*n) :
    Function.Injective (markedJets s S m p q) ↔ (n:ℤ)-2*(numbers D).x ≤ 2*m := by
  apply marked_iff
  intro _
  rw [← period_square]
  exact equal_nonresonance s n M u a

end
end EPI.Elliptic.Binary
