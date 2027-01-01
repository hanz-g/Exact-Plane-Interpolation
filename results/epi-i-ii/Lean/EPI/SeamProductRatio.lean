import EPI.SeamProductPrimitive

/-! The affine coordinate of a primitive root exists and is unique with no field or locality hypothesis. -/
namespace EPI.Incidence.Coble.BridgeProduct
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.SplitSections
open EPI.Incidence.Coble.ProjectiveRows
open Polynomial Bridge
variable {A B K : Type*} [CommRing A] [CommRing B] [Field K] {e : FieldOfDefinition →+* K}
variable {ι : Type*} [Fintype ι] {f : ι → A} {i j : ι} {σ : A →+* B}

variable {U V : Matrix2 A} {S T : Bin A} {r : Fin 11 → A}
variable {a b c d u v x y : A}

theorem ratio (l : IsUnit x) (y : A) : ∃! t, y = x*t := by
  obtain ⟨v,h⟩ := isUnit_iff_exists_inv.mp l
  have q : y = x*(v*y) := by rw [← mul_assoc,h,one_mul]
  exact ⟨v*y,q,fun _ s => l.mul_left_cancel (s.symm.trans q)⟩

theorem root_ratio (l : IsUnit x) (p : y = x*c) :
    productAt r x y = 0 ↔ (nodes r univ).eval c = 0 := by
  have g := productAt_scale r 1 c x
  rw [mul_one,← p] at g
  rw [g,unit_zero (l.pow _)]
  simp only [nodes,eval_prod,eval_sub,eval_C,eval_X,productAt,mul_one]

theorem fast_unique (h : Tests U r S T) (q : IsCoprime u v) (p : atPair u v S = 0) :
    IsUnit (U.left u v) ∧ ∃! t, (nodes r univ).eval t = 0 ∧ U.right u v = U.left u v*t := by
  have w := (h.fast _ _).mp p
  have l := first_unit (primitive h.det q) w
  obtain ⟨t,g,k⟩ := ratio l (U.right u v)
  exact ⟨l,t,⟨(root_ratio l g).mp w,g⟩,fun a b => k a b.2⟩

theorem slow_unique (h : Tests U r S T) (q : IsCoprime u v) (p : atPair u v T = 0) :
    U.left u v = 0 ∧ IsUnit (U.right u v) :=
  ⟨(h.slow _ _).mp p,second_unit (primitive h.det q) ((h.slow _ _).mp p)⟩
end
end EPI.Incidence.Coble.BridgeProduct
