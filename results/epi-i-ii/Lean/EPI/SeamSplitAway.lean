import EPI.SeamSplitCover
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-! On the two actual localizations the equations split, including after nonreduced base change. -/
namespace EPI.Incidence.Coble.SplitSections
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPIOneMarkedRees EPI.PolynomialJet Bridge
open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastSmooth
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {D : Expansion K 11} {E : Expansion K 1}
variable {M : Frame K} {z ν : Fin 2 → K} {x y : K}

open MvPolynomial

variable {ρ : Bin K →+* A}

variable [CharZero K] [IsAlgClosed K] [Algebra K A] [Algebra.FiniteType K A]

variable [IsReduced A]

theorem OnCenter.away (p : OnCenter e D E ρ) (x y : K) :
    IsSplit e D E x y
      ((algebraMap A (Localization.Away (baseDet e D E ρ x y))).comp ρ) := by
  let t := baseDet e D E ρ x y
  let B := Localization.Away t
  have q := p.pull (IsScalarTower.toAlgHom K A B)
  apply q.separates
  exact IsLocalization.Away.algebraMap_isUnit t

theorem OnCenter.lift (p : OnCenter e D E ρ) (σ : A →+* B)
    (d : IsUnit (σ (baseDet e D E ρ x y))) :
    IsSplit e D E x y (σ.comp ρ) := by
  let t := baseDet e D E ρ x y
  let l := IsLocalization.Away.lift (S:=Localization.Away t) t d
  have b := SplitSections.pull (p.away x y) l
  have g : l.comp (algebraMap A (Localization.Away t)) = σ :=
    IsLocalization.Away.lift_comp t d
  rwa [← RingHom.comp_assoc,g] at b
end
end EPI.Incidence.Coble.SplitSections
