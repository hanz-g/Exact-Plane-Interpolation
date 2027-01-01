import EPI.SeamProductRepresent

/-! Sheared representatives act on the point spaces by pullback along the coordinate identifications. -/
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

variable (g : Tests U r S T) (h : Tests V r S' T')

def transit (g : Tests U r S T) (h : Tests V r S' T') : Orbit S ≃ Orbit S' :=
  (classify g).trans (classify h).symm

theorem ratio_transport (k : RelatedRows U V a b c) (x y t : A) :
    V.right (a*x+b*y) y = V.left (a*x+b*y) y*t ↔ U.right x y = U.left x y*t := by
  rw [k.left,k.right,mul_assoc]
  exact ⟨k.scale.mul_left_cancel,congrArg (c*·)⟩

theorem transit_lift (k : RelatedRows U V a b c) (w : Lift S) (z : Lift S')
    (l : z.1 = (a*w.1.1+b*w.1.2,w.1.2)) :
    transit g h (rayClass S w) = rayClass S' z := by
  apply (classify h).injective
  rw [transit,Equiv.trans_apply,Equiv.apply_symm_apply,eq_comm,classify_iff,l]
  exact (ratio_transport k _ _ _).mpr ((classify_iff g w _).mp rfl)

theorem transit_cross (w : Orbit S) (z : FastRing U S) :
    fastPoints q h (transit g h w) (cross p q d z) = fastPoints p g w z := by
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [cross_apply,fastPoints_apply,fastPoints_apply,transit,Equiv.trans_apply,
    Equiv.apply_symm_apply]

theorem transit_pole (w : Orbit T) (w' : Orbit T') (z : SlowRing U T) :
    slowPoints q h w' (poleCross p q z) = slowPoints p g w z := by
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [poleCross_apply,slowPoints_apply,slowPoints_apply]
end
end EPI.Incidence.Coble.BridgeProduct
