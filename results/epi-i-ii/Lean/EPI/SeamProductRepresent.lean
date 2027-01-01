import EPI.SeamProductClasses

/-! The full orbit spaces are represented by the actual dehomogenized rings. -/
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

variable {W : Matrix2 A} {S' T' S'' T'' : Bin A}
variable (p : SplitSections.Separates U r S T) (q : SplitSections.Separates V r S' T')
variable (l : SplitSections.Separates W r S'' T'') (d : Distinct r)

def restrict {R Z : Type*} [CommRing R] [CommRing Z] [Algebra A R] [Algebra A Z]
    (g : R ≃ₐ[A] Z) : (Z →ₐ[A] A) ≃ (R →ₐ[A] A) where
  toFun f := f.comp g.toAlgHom
  invFun h := h.comp g.symm.toAlgHom
  left_inv f := by ext t; simp
  right_inv h := by ext t; simp

def fastPoints (g : Tests U r S T) : Orbit S ≃ (FastRing U S →ₐ[A] A) :=
  (classify g).trans ((rootPoints r).trans (restrict (Ideal.quotientEquivAlgOfEq A (fast_ideal p))))

theorem fastPoints_apply (g : Tests U r S T) (z : Orbit S) (P : Polynomial A) :
    fastPoints p g z (Ideal.Quotient.mk _ P) = P.eval (classify g z).1 := by
  change rootPoints r (classify g z)
    (Ideal.quotientEquivAlgOfEq A (fast_ideal p) (Ideal.Quotient.mk _ P)) = _
  rw [Ideal.quotientEquivAlgOfEq_mk]
  rfl

theorem scalar_point (φ : A →ₐ[A] A) (x : A) : φ x = x := φ.commutes x

def slowPoints (g : Tests U r S T) : Orbit T ≃ (SlowRing U T →ₐ[A] A) :=
  Equiv.trans (show Orbit T ≃ (A →ₐ[A] A) from
    { toFun := fun _ => AlgHom.id A A
      invFun := fun _ => slowClass g
      left_inv := fun z => (slowClass_unique g z).symm
      right_inv := fun f => AlgHom.ext (fun x => (scalar_point f x).symm) })
    (restrict (slowEquiv p))

theorem slowPoints_apply (g : Tests U r S T) (z : Orbit T) (P : Polynomial A) :
    slowPoints p g z (Ideal.Quotient.mk _ P) = P.eval 0 :=
  slow_apply p P
end
end EPI.Incidence.Coble.BridgeProduct
