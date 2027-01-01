import EPI.SeamProjectiveTests

/-! A single unit multiplier is forced by any change preserving the two equations. No pointwise reduction is needed. -/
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

structure RelatedRows (U V : Matrix2 A) (a b k : A) : Prop where
  src : IsUnit U.det
  tgt : IsUnit V.det
  factor : IsUnit a
  scale : IsUnit k
  left : ∀ x y, V.left (a*x+b*y) y = k*U.left x y
  right : ∀ x y, V.right (a*x+b*y) y = k*U.right x y

theorem unit_change [CharZero K] (e : FieldOfDefinition →+* K) (σ : K →+* A)
    (p : Tests U (σ ∘ parameters (point e)) S T)
    (q : Tests V (σ ∘ parameters (point e)) S' T') (a : IsUnit α)
    (f : ∀ x y, atPair x y S = 0 → atPair (α*x+β*y) y S' = 0)
    (s : ∀ x y, atPair x y T = 0 → atPair (α*x+β*y) y T' = 0) :
    ∃ k, RelatedRows U V α β k := by
  have t : IsUnit (shear V α β).det := by rw [shear_det];exact a.mul q.det
  have g (x y : A) (h : U.left x y = 0) : (shear V α β).left x y = 0 := by
    rw [shear_left]
    exact (q.slow _ _).mp (s _ _ ((p.slow _ _).mpr h))
  have m (x y : A)
      (h : productAt (σ ∘ parameters (point e)) (U.left x y) (U.right x y) = 0) :
      productAt (σ ∘ parameters (point e)) ((shear V α β).left x y)
        ((shear V α β).right x y) = 0 := by
    rw [shear_left,shear_right]
    exact (q.fast _ _).mp (f _ _ ((p.fast _ _).mpr h))
  obtain ⟨k,n,b⟩ := marked_proportional (M:=U.coords p.det) (N:=(shear V α β).coords t) e σ g m
  refine ⟨k,p.det,q.det,a,n,fun x y => ?_,fun x y => ?_⟩
  · rw [← shear_left]
    exact (b x y).1
  rw [← shear_right]
  exact (b x y).2
end
end EPI.Incidence.Coble.ProjectiveRows
