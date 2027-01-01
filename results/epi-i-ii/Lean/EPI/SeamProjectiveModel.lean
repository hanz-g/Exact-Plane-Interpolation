import EPI.SeamProjectiveCocycle

/-! Closed Rees points over a ring are precisely the vanishing tests for the reduced binary layers. -/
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

def closed (ρ : Bin K →+* A) : Plane K →+* A :=
  ρ.comp (MvPolynomial.map PowerSeries.constantCoeff)

theorem closed_C (ρ : Bin K →+* A) (c : PowerSeries K) :
    closed ρ (C c) = ρ (C (PowerSeries.constantCoeff c)) := by
  rw [closed,RingHom.comp_apply,map_C]

theorem closed_X (ρ : Bin K →+* A) (i : Fin 2) :
    closed ρ (X i) = ρ (X i) := by rw [closed,RingHom.comp_apply,map_X]

theorem closed_param (ρ : Bin K →+* A) : closed ρ (C PowerSeries.X) = 0 := by
  rw [closed_C,PowerSeries.constantCoeff_X,map_zero,map_zero]

theorem model (p : ρ (residualBase H) = 0) (a b : A) :
    ModelPoint H (closed ρ) a b ↔
      atPair a b (MvPolynomial.map ρ (Seam.polynomial (residualRows H))) = 0 := by
  have j : closed ρ H.base = 0 := p
  have r : MvPolynomial.map (closed ρ) (Seam.polynomial H.layer) =
      MvPolynomial.map ρ (Seam.polynomial (residualRows H)) := by
    rw [Seam.polynomial_map,Seam.polynomial_map]
    rfl
  simp only [ModelPoint,ReesChange.Locus,ReesChange.On,ReesChange.Vanishes,closed_param,j,zero_mul,true_and,r]

def matrix (e : FieldOfDefinition →+* K) (D : Expansion K 11) (E : Expansion K 1)
    (x y : K) (ρ : Bin K →+* A) := (NewtonFrame.chart e D E x y).map ρ

structure Active (e : FieldOfDefinition →+* K) (D : Expansion K 11) (E : Expansion K 1)
    (x y : K) (ρ : Bin K →+* A) : Prop where
  pair : IsSplit e D E x y ρ
  center : ρ (residualBase D) = 0
  same : E.base = D.base
end
end EPI.Incidence.Coble.ProjectiveRows
