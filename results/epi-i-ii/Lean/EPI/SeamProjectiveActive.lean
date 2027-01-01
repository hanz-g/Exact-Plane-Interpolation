import EPI.SeamProjectiveModel

/-! On an open with a split frame the two Rees point functors are the actual homogeneous vanishing tests. -/
namespace EPI.Incidence.Coble.ProjectiveRows
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.SplitSections
open EPIOneMarkedRees EPI.PolynomialJet Bridge
open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastSmooth
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {D : Expansion K 11} {E : Expansion K 1}
variable {M : Frame K} {z ν : Fin 2 → K} {x y : K}

open MvPolynomial

variable {D' : Expansion K 11} {E' : Expansion K 1} {m n : ℕ} {H : Expansion K m}
variable {ρ ξ : Bin K →+* A} {x' y' : K} {α β u t a b k : A}

theorem Active.tests (p : Active e D E x y ρ) :
    Tests (matrix e D E x y ρ) (ρ.comp C ∘ parameters (point e))
      (MvPolynomial.map ρ (SplitSections.fastForm D)) (MvPolynomial.map ρ (SplitSections.slowForm E)) := by
  apply ProjectiveRows.tests p.pair
  · rw [SplitSections.fastForm,Seam.polynomial_map]
    exact poly_hom _
  rw [SplitSections.slowForm,Seam.polynomial_map]
  exact poly_hom _

theorem Active.fast (p : Active e D E x y ρ) (a b : A) :
    ModelPoint D (closed ρ) a b ↔
    atPair a b (MvPolynomial.map ρ (SplitSections.fastForm D)) = 0 :=
  model p.center _ _

theorem Active.slow (p : Active e D E x y ρ) (a b : A) :
    ModelPoint E (closed ρ) a b ↔ atPair a b (MvPolynomial.map ρ (SplitSections.slowForm E)) = 0 :=
  model (H:=E) (by rw [residualBase,p.same];exact p.center) _ _
end
end EPI.Incidence.Coble.ProjectiveRows
