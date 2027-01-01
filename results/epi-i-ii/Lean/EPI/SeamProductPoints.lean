import EPI.SeamProductScale

/-! The root algebra represents solutions, including over disconnected or nonreduced rings. -/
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

abbrev Root (r : Fin 11 → A) := {x : A // (nodes r univ).eval x = 0}

def chartRoot (r : Fin 11 → A) (x : A) (w : (nodes r univ).eval x = 0) :
    RootAlgebra r →ₐ[A] A :=
  Ideal.Quotient.liftₐ _ (aeval x) fun P h => by
    obtain ⟨Q,rfl⟩ := Ideal.mem_span_singleton.mp h
    rw [map_mul,show aeval x (nodes r univ) = 0 from w,zero_mul]

theorem hom_val (φ : RootAlgebra r →ₐ[A] A) (P : Polynomial A) :
    φ (Ideal.Quotient.mk _ P) = P.eval (φ (Ideal.Quotient.mk _ X)) := by
  let ψ := φ.comp (Ideal.Quotient.mkₐ A (Ideal.span {nodes r univ}))
  have h : ψ = aeval (φ (Ideal.Quotient.mk _ X)) := by
    apply Polynomial.algHom_ext
    rw [aeval_X]
    rfl
  change ψ P = _
  rw [h]
  rfl

def rootPoints (r : Fin 11 → A) : Root r ≃ (RootAlgebra r →ₐ[A] A) where
  toFun x := chartRoot r x.1 x.2
  invFun φ := ⟨φ (Ideal.Quotient.mk _ X),by
    rw [← hom_val φ,Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _)),map_zero]⟩
  left_inv x := by
    apply Subtype.ext
    exact aeval_X x.1
  right_inv φ := by
    apply AlgHom.ext
    intro u
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective u
    exact (hom_val φ P).symm
end
end EPI.Incidence.Coble.BridgeProduct
