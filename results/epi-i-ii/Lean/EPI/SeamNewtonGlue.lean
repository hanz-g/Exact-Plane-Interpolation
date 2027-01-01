import EPI.SeamNewtonDirections

/-! Every actual simultaneous overlap makes the twelve projective section columns agree. -/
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

variable {D' : Expansion K 11} {E' : Expansion K 1} {z' ν' : Fin 2 → K} {x' y' a b : K}

def act (a b : A) (w : A × A) := (a*w.1+b*w.2,w.2)

def Glues (f : Fin 11 → A) (P Q : Matrix2 A) (a b : A) :=
  (∀ j, area (act a b (direction P (f j))) (direction Q (f j)) = 0) ∧
    area (act a b (pole P)) (pole Q) = 0

theorem area_direction (P : Matrix2 A) (f u v : A) :
    area (u,v) (direction P f) = -sectionEq P f u v := by
  simp only [area,direction,sectionEq]
  ring

theorem area_pole (P : Matrix2 A) (u v : A) :
    area (u,v) (pole P) = P.left u v := by
  simp only [area,pole,Matrix2.left]
  ring

theorem glues [CharZero K] (d : Located e D E z ν) (h : Good e D E x y z)
    (d' : Located e D' E' z' ν') (h' : Good e D' E' x' y' z')
    (k : Matches D E (residue z) D' E' (residue z') a b) :
    Glues (parameters (point e)) ((chart e D E x y).map (MvPolynomial.eval z))
      ((chart e D' E' x' y').map (MvPolynomial.eval z')) a b := by
  constructor
  · intro j
    rw [act,area_direction,neg_eq_zero,← equation d' h',← k.tag,equation d h]
    exact direction_zero _ _
  rw [act,area_pole]
  apply ((output_reads d' h').slow _ _).mp
  apply (k.roots _ _).2.mpr
  apply ((output_reads d h).slow _ _).mpr
  exact (images ((chart e D E x y).map (MvPolynomial.eval z)) 0).2.2.1
end
end EPI.Incidence.Coble.NewtonFrame
