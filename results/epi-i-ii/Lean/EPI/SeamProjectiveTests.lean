import EPI.SeamProjectiveEvaluate

/-! The two tests detect a frame over arbitrary algebras and transform under a normal shear. -/
namespace EPI.Incidence.Coble.ProjectiveRows
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.SplitSections
open MvPolynomial Bridge
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {n m : ℕ}
variable {P Q : Matrix2 K} {F G : Bin K} {e : FieldOfDefinition →+* K}
variable {v : Fin (11+1) → K} {f : Fin 11 → K} {c d : K}

variable {U : Matrix2 A} {S T : Bin A} {r : Fin 11 → A}
variable {V W : Matrix2 A} {S' T' : Bin A} {α β k l u w : A} {σ : K →+* A}

structure Tests (U : Matrix2 A) (r : Fin 11 → A) (S T : Bin A) : Prop where
  det : IsUnit U.det
  fast : ∀ x y, atPair x y S = 0 ↔ productAt r (U.left x y) (U.right x y) = 0
  slow : ∀ x y, atPair x y T = 0 ↔ U.left x y = 0

theorem tests (p : SplitSections.Separates U r S T) (g : S.IsHomogeneous 11)
    (h : T.IsHomogeneous 1) : Tests U r S T := by
  refine ⟨p.frame,fun x y => ?_,fun x y => ?_⟩
  · rw [← unit_zero (p.frame.pow 11),fast_eval p g,unit_zero p.pole_unit]
  rw [← unit_zero p.frame,slow_eval p h,unit_zero p.zero_unit]

def shear (V : Matrix2 A) (a b : A) : Matrix2 A :=
  ⟨V.s*a,V.s*b+V.r,V.q*a,V.q*b+V.t⟩

theorem shear_left (V : Matrix2 A) (a b x y : A) :
    (shear V a b).left x y = V.left (a*x+b*y) y := by
  simp only [shear,Matrix2.left]
  ring

theorem shear_right (V : Matrix2 A) (a b x y : A) :
    (shear V a b).right x y = V.right (a*x+b*y) y := by
  simp only [shear,Matrix2.right]
  ring

theorem shear_det (V : Matrix2 A) (a b : A) :
    (shear V a b).det = a*V.det := by
  simp only [shear,Matrix2.det]
  ring
end
end EPI.Incidence.Coble.ProjectiveRows
