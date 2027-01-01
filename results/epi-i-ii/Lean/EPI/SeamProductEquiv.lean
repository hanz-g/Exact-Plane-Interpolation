import EPI.SeamProductChart

/-! Actual dehomogenized rings, with their coordinate functions. -/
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

abbrev FastRing (U : Matrix2 A) (S : Bin A) := Polynomial A ⧸ Ideal.span {fastChart U S}
abbrev SlowRing (U : Matrix2 A) (T : Bin A) := Polynomial A ⧸ Ideal.span {slowChart U T}

def fastEquiv (h : SplitSections.Separates U r S T) (d : Distinct r) : FastRing U S ≃ₐ[A] (Fin 11 → A) :=
  (Ideal.quotientEquivAlgOfEq A (fast_ideal h)).trans (split d)

theorem fast_apply (h : SplitSections.Separates U r S T) (d : Distinct r)
    (P : Polynomial A) (j : Fin 11) :
    fastEquiv h d (Ideal.Quotient.mk _ P) j = P.eval (r j) := by
  rw [fastEquiv,AlgEquiv.trans_apply,Ideal.quotientEquivAlgOfEq_mk,split_apply]

theorem slow_zero (h : SplitSections.Separates U r S T) :
    Ideal.span {slowChart U T} = Ideal.span {X-C (0:A)} := by rw [map_zero,sub_zero,slow_ideal h]

def slowEquiv (h : SplitSections.Separates U r S T) : SlowRing U T ≃ₐ[A] A :=
  (Ideal.quotientEquivAlgOfEq A (slow_zero h)).trans (Polynomial.quotientSpanXSubCAlgEquiv 0)

theorem slow_apply (h : SplitSections.Separates U r S T) (P : Polynomial A) :
    slowEquiv h (Ideal.Quotient.mk _ P) = P.eval 0 := by
  rw [slowEquiv,AlgEquiv.trans_apply,Ideal.quotientEquivAlgOfEq_mk]
  exact Polynomial.quotientSpanXSubCAlgEquiv_mk 0 P
end
end EPI.Incidence.Coble.BridgeProduct
