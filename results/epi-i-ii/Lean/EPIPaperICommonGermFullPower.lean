import EPIPaperICommonGermCostFormula

/-! Vanishing conditions on the genuine quotient coefficients cost at most the row lengths. -/
namespace EPI.Incidence.Coble.TwoWeights.Branch
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K S : Type u} [Field K] [Field S] [Algebra K S]
variable {v : Ten → K × K} {f s : Bin K} {P : Fin 2 → K} {A B D : Div}
variable {ρ : Coord s →ₐ[K] PowerSeries S}

open EPI.Mixed EPI.Elliptic

open BinaryFrame
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
   (i : Function.Injective v) (t : AtTrace (K:=K) (traceIdeal G C.ideal) K)
   (R : G.rows) (D : Div)

variable {i t R D} (b : FrameAt i t R D)
variable {n o : ℕ} {L : Powers} {z : ℚ}
open Disk
open scoped LaurentSeries
variable {k : Type u} [Field k] [CharZero k] [Algebra (LaurentSeries k) S]
    {τ : Torus k D} {l : ℕ → ℤ}
variable {a : ℤ} {c : ℕ} {m w : ℝ}
open Module

variable {τ₀ τ₁ : Torus k D} {d e r : ℕ}
open MonoidalCategory AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision

abbrev fullPower (i : Function.Injective v) (R : G.rows) (D : Div) (n : ℕ) :=
  Γ(symPow R.E n ⊗ (onCurve G (markedLine (separate i) D)).obj,⊤)

def fullRank (i : Function.Injective v) (R : G.rows) (D : Div) (n : ℕ) :=
  finrank K (fullPower i R D n)

theorem marked_cost (i : Function.Injective v) (R : G.rows) (D : Div)
    (u : Lift.MeetsAway C G) (a : ℤ) (c : ℕ) (p : 0 ≤ w) :
    fullRank i R D c ≤ finrank K (slowSections i R D C a c w c) +
      ∑ j : Fin (c+1), slowWeights a c w j := by
  have := Disk.curve_proper G
  obtain ⟨P⟩ := rational_trace u
  exact trace_cost (M:=conormalBundle G.cartier) R.short
    (onCurve G (markedLine (separate i) D)) G.ideal.subschemeι
    C.cartier P (slowWeights_mono a c p) c

end
end EPI.Incidence.Coble.TwoWeights.Branch
