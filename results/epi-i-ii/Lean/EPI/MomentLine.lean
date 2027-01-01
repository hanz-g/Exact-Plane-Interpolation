import EPI.MomentReverse
import Mathlib.Algebra.Polynomial.Taylor

/-! Polynomial model of the normalized section map, with jet mark 0 and fourth end at infinity. D i clears the first three ends in a common frame. -/

namespace EPI.Moment.Line
noncomputable section
set_option autoImplicit false
open Finset

open Module LinearMap Polynomial

structure Chain (a : ℕ) (L : ℕ → ℤ) {K : Type*} [Field K] (D : ℕ → K[X]) : Prop where
  regular : ∀ i, i < a → IsCoprime (D i) X
  nonzero : ∀ i, i < a → D i ≠ 0
  degree : ∀ i, i < a → ((D i).natDegree:ℤ) = L (a-1)-L i
  nested : ∀ i j, i ≤ j → j < a → D j ∣ D i

abbrev Source (K : Type*) [Field K] (a : ℕ) (e : ℤ) (L R : ℕ → ℤ) :=
  (i : Fin a) → degreeLT K (e+1+L i.val+R i.val).toNat
abbrev Target (K : Type*) (a : ℕ) (q : ℕ → ℕ) := (i : Fin a) → Fin (q i.val) → K

variable {K : Type*} [Field K] {a i j k : ℕ} {e : ℤ} {L R : ℕ → ℤ}
    {q : ℕ → ℕ} {D : ℕ → K[X]}

def column (a : ℕ) (e : ℤ) (L R : ℕ → ℤ) (D : ℕ → K[X]) (i : ℕ) :
    Source K a e L R →ₗ[K] K[X] :=
  if h : i < a then (LinearMap.mulLeft K (D i)).comp
    ((degreeLT K _).subtype.comp (LinearMap.proj (⟨i,h⟩ : Fin a))) else 0

def row (a : ℕ) (e : ℤ) (L R : ℕ → ℤ) (D : ℕ → K[X]) (k : ℕ) :
    Source K a e L R →ₗ[K] K[X] :=
  ∑ i ∈ range a, ((a-1-i).choose k:K) • column a e L R D i

def jets (a : ℕ) (e : ℤ) (L R : ℕ → ℤ) (D : ℕ → K[X]) (q : ℕ → ℕ) :
    Source K a e L R →ₗ[K] Target K a q :=
  LinearMap.pi fun k : Fin a => LinearMap.pi fun i : Fin (q k.val) =>
    (lcoeff K i.val).comp (row a e L R D k.val)

theorem column_eq (x : Source K a e L R) (u : i < a) :
    column a e L R D i x = D i * (x ⟨i,u⟩).val := by
  rw [column,dite_eq_left u]
  rfl

theorem row_eq (x : Source K a e L R) :
    row a e L R D k x = ∑ i ∈ range a, ((a-1-i).choose k:K) • column a e L R D i x := by
  simp only [row,LinearMap.sum_apply,LinearMap.smul_apply]

theorem jet_dvd (x : ker (jets a e L R D q)) (u : k < a) :
    X^(q k) ∣ row a e L R D k x.val := by
  apply X_pow_dvd_iff.mpr
  intro i g
  have w := LinearMap.mem_ker.mp x.property
  exact congrFun (congrFun w (⟨k,u⟩ : Fin a)) (⟨i,g⟩ : Fin (q k))

end
end EPI.Moment.Line
