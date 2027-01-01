import EPI.SeamNewtonMatrix

/-! A polynomial multiple of the frame preserves the slow pole and every fast tag. -/
namespace EPI.Incidence.Coble.NewtonFrame
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame
open Polynomial Bridge
variable {K : Type*} [Field K] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {f : ι → A} {g : ι → K}
variable {p : Polynomial K} {a b c d : K} {e : FieldOfDefinition →+* K}
variable {m n : ℕ}

variable {h : Fin 11 → K} {F : Polynomial A}

open EPI.Incidence.Coble.FastContacts
variable {x y l r : K} {M : Frame K} {v : Fin (11+1) → K}

structure Multiple (P : Matrix2 K) (M : Frame K) : Prop where
  ratio : ∃ k : K, k ≠ 0 ∧ ∀ u v, P.left u v = k*M.left u v ∧ P.right u v = k*M.right u v

variable {P : Matrix2 K}

theorem Multiple.det (k : Multiple P M) : P.det ≠ 0 := by
  obtain ⟨a,n,d⟩ := k.ratio
  have g := d 1 0
  have h := d 0 1
  simp only [Matrix2.left,Matrix2.right,Frame.left,Frame.right,mul_one,mul_zero,add_zero,
    zero_add] at g h
  rw [Matrix2.det,g.1,g.2,h.1,h.2,show a*M.s*(a*M.t)-a*M.r*(a*M.q) =
    a^2*(M.s*M.t-M.r*M.q) by ring]
  exact mul_ne_zero (pow_ne_zero _ n) M.invertible

theorem Multiple.hit (k : Multiple P M) (x : Point K) (u v : K) (j : Fin 11) :
    Hit x (P.frame k.det) u v j ↔ Hit x M u v j := by
  obtain ⟨a,n,d⟩ := k.ratio
  change P.right u v = parameters x j * P.left u v ↔ _
  rw [(d u v).1,(d u v).2,mul_left_comm (parameters x j) a,mul_right_inj' n]
  rfl

theorem Multiple.pole (k : Multiple P M) (u v : K) :
    (P.frame k.det).left u v = 0 ↔ M.left u v = 0 := by
  obtain ⟨a,n,d⟩ := k.ratio
  change P.left u v = 0 ↔ _
  rw [(d u v).1,mul_eq_zero_iff_left n]
end
end EPI.Incidence.Coble.NewtonFrame
