import EPI.SeamProductDirections

/-! A unique unit converts the canonical vector into a prescribed unimodular lift. -/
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

theorem unit_ratio (l : IsUnit x) (w : IsUnit y) : ∃! c, IsUnit c ∧ y = c*x := by
  obtain ⟨c,h,b⟩ := ratio l y
  rw [mul_comm] at h
  have k : IsUnit c := isUnit_of_mul_isUnit_left (h ▸ w : IsUnit (c*x))
  exact ⟨c,⟨k,h⟩,fun a ha => b a (ha.2.trans (mul_comm _ _))⟩

def Scales (c x y : A) (v : A × A) : Prop :=
  IsUnit c ∧ x = c*v.1 ∧ y = c*v.2

theorem scale_left (P : Matrix2 A) (c x y : A) :
    P.left (c*x) (c*y) = c*P.left x y := by unfold Matrix2.left; ring

theorem scale_right (P : Matrix2 A) (c x y : A) :
    P.right (c*x) (c*y) = c*P.right x y := by unfold Matrix2.right; ring

theorem fast_repr (p : IsUnit U.det) (q : IsUnit (U.left x y)) (t : A) :
    U.right x y = U.left x y*t ↔ ∃! c, Scales c x y (direction U t) := by
  constructor
  · intro w
    obtain ⟨c,k,z⟩ := unit_ratio p q
    refine ⟨c,⟨k.1,recover p ?_ ?_⟩,?_⟩
    · rw [scale_left,(images U t).1,k.2]
    · rw [scale_right,(images U t).2.1,w,k.2,mul_assoc]
    intro d h
    refine z d ⟨h.1,?_⟩
    rw [h.2.1,h.2.2,scale_left,(images U t).1]
  rintro ⟨c,h,_⟩
  rw [h.2.1,h.2.2,scale_left,scale_right,(images U t).1,(images U t).2.1,mul_assoc]

theorem slow_repr (p : IsUnit U.det) (q : IsUnit (U.right x y)) (w : U.left x y = 0) :
    ∃! c, Scales c x y (pole U) := by
  obtain ⟨c,k,z⟩ := unit_ratio p q
  refine ⟨c,⟨k.1,recover p ?_ ?_⟩,?_⟩
  · rw [scale_left,(images U 0).2.2.1,mul_zero,w]
  · rw [scale_right,(images U 0).2.2.2,k.2]
  intro d h
  refine z d ⟨h.1,?_⟩
  rw [h.2.1,h.2.2,scale_right,(images U 0).2.2.2]
end
end EPI.Incidence.Coble.BridgeProduct
