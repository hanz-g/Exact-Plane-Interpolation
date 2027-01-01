import EPI.SeamProductConnected

/-! Comparison of coordinate rings and all primitive solutions, plus the connected-base criterion. -/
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

structure Presentation (U : Matrix2 A) (r : Fin 11 → A) (S T : Bin A) where
  fast : FastRing U S ≃ₐ[A] (Fin 11 → A)
  slow : SlowRing U T ≃ₐ[A] A
  evalFast : ∀ (P : Polynomial A) (i : Fin 11), fast (Ideal.Quotient.mk _ P) i = P.eval (r i)
  evalSlow : ∀ P : Polynomial A, slow (Ideal.Quotient.mk _ P) = P.eval 0
  sectionFast : Orbit S ≃ (FastRing U S →ₐ[A] A)
  sectionSlow : Orbit T ≃ (SlowRing U T →ₐ[A] A)
  value : ∀ w : Lift S, let t := sectionFast (rayClass S w) (Ideal.Quotient.mk _ X)
                       U.right w.1.1 w.1.2 = U.left w.1.1 w.1.2*t
  unique : ∀ w z : Orbit T, w = z

def present (p : SplitSections.Separates U r S T) (g : Tests U r S T) (d : Distinct r) :
    Presentation U r S T where
  fast := fastEquiv p d
  slow := slowEquiv p
  evalFast := fast_apply p d
  evalSlow := slow_apply p
  sectionFast := fastPoints p g
  sectionSlow := slowPoints p g
  value w := by
    dsimp only
    rw [fastPoints_apply,eval_X]
    exact (classify_iff g w _).mp rfl
  unique w z := (slowClass_unique g w).trans (slowClass_unique g z).symm

theorem single_label [Nontrivial A] (g : Tests U r S T) (d : Distinct r)
    (c : ∀ y : A, IsIdempotentElem y → y = 0 ∨ y = 1) (w : Lift S) :
    ∃! i, U.right w.1.1 w.1.2 = U.left w.1.1 w.1.2*r i := by
  have l := (fast_unique g w.2.1 w.2.2).1
  have k := (classify_iff g w _).mp rfl
  obtain ⟨i,h,s⟩ := connected_root d (classify g (rayClass S w)) c
  exact ⟨i,k.trans (congrArg (_*·) h),fun j z => s j (l.mul_left_cancel (k.symm.trans z))⟩
end
end EPI.Incidence.Coble.BridgeProduct
