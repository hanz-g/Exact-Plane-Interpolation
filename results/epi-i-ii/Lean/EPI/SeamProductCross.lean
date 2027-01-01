import EPI.SeamProductEquiv

/-! Algebra identifications preserve the root coordinate on all intersections. -/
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

def cross (p : SplitSections.Separates U r S T) (q : SplitSections.Separates V r S' T')
    (d : Distinct r) : FastRing U S ≃ₐ[A] FastRing V S' :=
  (fastEquiv p d).trans (fastEquiv q d).symm

def poleCross (p : SplitSections.Separates U r S T) (q : SplitSections.Separates V r S' T') :
    SlowRing U T ≃ₐ[A] SlowRing V T' :=
  (slowEquiv p).trans (slowEquiv q).symm

theorem cross_apply (P : Polynomial A) :
    cross p q d (Ideal.Quotient.mk _ P) = Ideal.Quotient.mk _ P := by
  apply (fastEquiv q d).injective
  rw [cross,AlgEquiv.trans_apply,AlgEquiv.apply_symm_apply]
  funext i
  rw [fast_apply,fast_apply]

theorem poleCross_apply (P : Polynomial A) :
    poleCross p q (Ideal.Quotient.mk _ P) = Ideal.Quotient.mk _ P := by
  apply (slowEquiv q).injective
  rw [poleCross,AlgEquiv.trans_apply,AlgEquiv.apply_symm_apply,slow_apply,slow_apply]

theorem cross_cocycle (x : FastRing U S) :
    cross q l d (cross p q d x) = cross p l d x := by
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [cross_apply,cross_apply,cross_apply]

theorem poleCross_cocycle (x : SlowRing U T) :
    poleCross q l (poleCross p q x) = poleCross p l x := by
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [poleCross_apply,poleCross_apply,poleCross_apply]
end
end EPI.Incidence.Coble.BridgeProduct
