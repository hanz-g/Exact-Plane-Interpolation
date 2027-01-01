import EPI.SeamProductBaseChange

/-! Primitive representatives for the roots and the pole. -/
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

theorem coprime_of_unit {s t : A} (h : IsUnit (s*x+t*y)) : IsCoprime x y := by
  obtain ⟨z,k⟩ := isUnit_iff_exists_inv.mp h
  exact ⟨z*s,z*t,by linear_combination k⟩

theorem direction_coprime (g : IsUnit U.det) (x : A) :
    IsCoprime (direction U x).1 (direction U x).2 :=
  coprime_of_unit (s:=U.s) (t:=U.r) ((images U x).1.symm ▸ g : IsUnit (U.left _ _))

theorem pole_coprime (g : IsUnit U.det) :
    IsCoprime (pole U).1 (pole U).2 :=
  coprime_of_unit (s:=U.q) (t:=U.t) ((images U 0).2.2.2.symm ▸ g : IsUnit (U.right _ _))

theorem direction_fast (p : Tests U r S T) (x : A) :
    atPair (direction U x).1 (direction U x).2 S = 0 ↔ (nodes r univ).eval x = 0 := by
  rw [p.fast,(images U x).1,(images U x).2.1,root_ratio p.det rfl]

theorem pole_slow (p : Tests U r S T) : atPair (pole U).1 (pole U).2 T = 0 :=
  (p.slow _ _).mpr (images U 0).2.2.1

theorem recover (g : IsUnit U.det) (l : U.left x y = U.left u v) (w : U.right x y = U.right u v) :
    x = u ∧ y = v := by
  unfold Matrix2.left at l
  unfold Matrix2.right at w
  constructor <;> apply g.mul_left_cancel <;> unfold Matrix2.det
  · linear_combination U.t*l - U.r*w
  linear_combination U.s*w - U.q*l
end
end EPI.Incidence.Coble.BridgeProduct
