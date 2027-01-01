import EPI.SeamSplitResult

/-! Homogeneous formulas carry the given fast and slow equations to the common root tests over any ring. -/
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

theorem inverse_eval (U : Matrix2 A) (h : S.IsHomogeneous n) (x y : A) :
    atPair (U.left x y) (U.right x y) (inverse U S) = U.det^n * atPair x y S := by
  rw [inverse_value,← Bridge.pair_scale h]
  simp only [Matrix2.left,Matrix2.right,Matrix2.det]
  congr 2 <;> ring

theorem fast_eval (p : SplitSections.Separates U r S T) (h : S.IsHomogeneous 11) (x y : A) :
    U.det^11 * atPair x y S = atPole U S * productAt r (U.left x y) (U.right x y) := by
  rw [← inverse_eval U h,p.fast,map_mul,pair_const,binary_value]

theorem slow_eval (p : SplitSections.Separates U r S T) (h : T.IsHomogeneous 1) (x y : A) :
    U.det * atPair x y T = atZero U T * U.left x y := by
  have a := inverse_eval U h x y
  rw [p.slow,map_mul,pair_const,pair_left,pow_one] at a
  exact a.symm

theorem unit_zero {x y : A} (q : IsUnit x) : x*y = 0 ↔ y = 0 := by
  exact ⟨fun k => q.mul_left_cancel (k.trans (mul_zero _).symm),fun k => by rw [k,mul_zero]⟩
end
end EPI.Incidence.Coble.ProjectiveRows
