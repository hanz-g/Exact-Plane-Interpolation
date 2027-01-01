import EPI.SeamNewtonMultiple

/-! Polynomial frames on two opens suffice over the entire set of good configurations. -/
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

variable {k : K} [CharZero K]

theorem formula_multiple (q : ReadsFast e v M)
    (p : ∀ u v, l*u+r*v = 0 ↔ M.left u v = 0) (h : l*x+r*y ≠ 0) :
    Multiple (Formula (parameters (point e)) v x y l r) M := by
  obtain ⟨a,b,k,w⟩ := axes p h
  have c := w.read q
  let d := divisor (parameters (point e)) (along v x y l r)
  refine ⟨d*k,mul_ne_zero c.regular w.scale,fun u t => ?_⟩
  simp only [Matrix2.left,Matrix2.right,Formula,c.linear,c.constant,
    mul_assoc d k,w.first,w.second]
  dsimp only [d]
  constructor <;> ring

omit [CharZero K] in
theorem slow_nonzero (p : ∀ u v, l*u+r*v = 0 ↔ M.left u v = 0) : l ≠ 0 ∨ r ≠ 0 := by
  by_contra! h
  have b := (p 1 0).mp (by simp [h])
  have c := (p 0 1).mp (by simp [h])
  simp only [Frame.left,mul_one,mul_zero,add_zero,zero_add] at b c
  exact M.invertible (by rw [b,c,zero_mul,zero_mul,sub_zero])

theorem formula_cover (q : ReadsFast e v M)
    (p : ∀ u v, l*u+r*v = 0 ↔ M.left u v = 0) :
    Multiple (Formula (parameters (point e)) v 1 0 l r) M ∨
    Multiple (Formula (parameters (point e)) v 0 1 l r) M := by
  rcases slow_nonzero p with h|h
  · exact .inl (formula_multiple q p (by simpa using h))
  exact .inr (formula_multiple q p (by simpa using h))
end
end EPI.Incidence.Coble.NewtonFrame
