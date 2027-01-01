import EPI.SeamNewtonOpen

/-! The recovered matrices read the intrinsic tags by polynomial linear equations at every geometric point. -/
namespace EPI.Incidence.Coble.NewtonFrame
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame
open EPIOneMarkedRees EPI.PolynomialJet Bridge
open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastSmooth
variable {K A : Type*} [Field K] [CommRing A]
variable {e : FieldOfDefinition →+* K} {D : Expansion K 11} {E : Expansion K 1}
variable {M : Frame K} {z ν : Fin 2 → K} {x y : K}

variable [CharZero K]

theorem output_reads (t : Located e D E z ν) (h : Good e D E x y z) :
    Reads e D E (residue z) (output h) := by
  obtain ⟨M,w⟩ := t.frame
  have k := w.reads t.center t.same
  have d := multiple w h
  exact ⟨fun u v => (k.fast u v).trans (exists_congr fun j => (d.hit _ _ _ j).symm),
    fun u v => (k.slow u v).trans (d.pole u v).symm⟩

def sectionRow (P : Matrix2 A) (f : A) : A × A := (P.q-f*P.s,P.t-f*P.r)

def sectionEq (P : Matrix2 A) (f u v : A) :=
  (sectionRow P f).1*u + (sectionRow P f).2*v

omit [CharZero K] in
theorem section_value (P : Matrix2 A) (f u v : A) :
    sectionEq P f u v = P.right u v - f*P.left u v := by
  simp only [sectionEq,sectionRow,Matrix2.left,Matrix2.right]
  ring

theorem equation (t : Located e D E z ν) (h : Good e D E x y z) (u v : K) (j : Fin 11) :
    Tagged e D E (residue z) u v j ↔
      sectionEq ((chart e D E x y).map (MvPolynomial.eval z)) (parameters (point e) j) u v = 0 := by
  rw [tag_iff (output_reads t h),section_value,sub_eq_zero]
  rfl
end
end EPI.Incidence.Coble.NewtonFrame
