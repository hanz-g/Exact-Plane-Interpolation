import EPI.SeamSplitReduction

/-! Evaluate the recovered frame on the actual layers. Its scalar-normalized inverse equations are exact. -/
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

def fastForm (D : Expansion K 11) := Seam.polynomial (residualRows D)
def slowForm (E : Expansion K 1) := Seam.polynomial (residualRows E)

def IsSplit (e : FieldOfDefinition →+* K) (D : Expansion K 11) (E : Expansion K 1)
    (x y : K) (ρ : Bin K →+* A) :=
  Separates ((NewtonFrame.chart e D E x y).map ρ)
    (ρ ∘ (C ∘ parameters (point e))) (MvPolynomial.map ρ (fastForm D))
      (MvPolynomial.map ρ (slowForm E))

theorem split_point [CharZero K] (l : Located e D E z ν) (p : Good e D E x y z) :
    IsSplit e D E x y (eval z) := by
  have u := output_reads l p
  have b : eval z (residualBase E) = 0 := by rw [residualBase,l.same];exact l.center
  have k : eval z ∘ (C ∘ parameters (point e)) = parameters (point e) := by
    funext i; simp
  rw [IsSplit,k,fastForm,slowForm,polynomial_map,polynomial_map]
  apply field (parameter_inj (point_solves e) (opens e))
  · rw [Matrix2.map_det]
    exact p
  · exact fun a b => (at_model l.center a b).symm.trans (u.fast _ _)
  exact fun a t => (at_model b a t).symm.trans (u.slow _ _)
end
end EPI.Incidence.Coble.SplitSections
