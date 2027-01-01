import EPI.SeamNewtonLine

/-! The affine coordinate of the roots relative to any column complementary to the slow direction. -/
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

structure Axes (M : Frame K) (x y l r a b k : K) : Prop where
  complementary : l*x+r*y ≠ 0
  slope_ne : a ≠ 0
  scale : k ≠ 0
  first : ∀ u v, k*M.left u v = a*(l*u+r*v)
  second : ∀ u v, k*M.right u v = (x*v-y*u)-b*(l*u+r*v)

theorem axes (q : ∀ u v, l*u+r*v = 0 ↔ M.left u v = 0) (p : l*x+r*y ≠ 0) :
    ∃ a b k, Axes M x y l r a b k := by
  have g := (q (-r) l).mp (by ring)
  have m := mt (q x y).mpr p
  have k : M.right (-r) l ≠ 0 := by
    intro h
    obtain ⟨f,j⟩ := remove_frame M (r:=0) (s:=0) (t:=0)
      (g.trans (zero_mul _).symm) (h.trans (zero_mul _).symm)
    apply p
    simp only [zero_mul,neg_eq_zero] at f j
    rw [f,j,zero_mul,zero_mul,add_zero]
  refine ⟨M.left x y / M.right (-r) l,-M.right x y / M.right (-r) l,
    (l*x+r*y)/M.right (-r) l,p,div_ne_zero m k,div_ne_zero p k,?_,?_⟩
  · intro u v
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    congr 1
    unfold Frame.left at g ⊢
    linear_combination (x*v-y*u)*g
  intro u v
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_iff k,sub_mul,div_mul_cancel₀ _ k]
  unfold Frame.right
  ring
end
end EPI.Incidence.Coble.NewtonFrame
