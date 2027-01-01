import EPIPaperICommonGermOneTest

/-! Transport smoothness and genus with the equality of the actual closed ideals. -/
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
open CurveEuler (HasGenus curveMap)
open BlowBase (coordsOf)


theorem geometry {A : Div} (Z : Realized K (strict v A)) {g n : ℕ}
    (h : Z.ideal = FiberEquation.curve v n f) (s : SmoothFiber.SmoothProper v n f)
    (p : HasGenus (curveMap v n f) g) :
    SmoothOfRelativeDimension 1 (Z.ideal.subscheme ↘ Spec (.of K)) ∧
    HasGenus (Z.ideal.subscheme ↘ Spec (.of K)) g := by
  change SmoothOfRelativeDimension 1 (Z.ideal.subschemeι ≫ family (coordsOf v)) ∧
    HasGenus (Z.ideal.subschemeι ≫ family (coordsOf v)) g
  rw [h]
  exact ⟨s.1,p⟩

theorem actual_test [IsAlgClosed K] [Infinite K] [IsIntegral G.ideal.subscheme]
    (i : Function.Injective v) (p : MarkedMeet.Single v fast slow f s P)
    (a : Actual v fast f) (b : Actual v slow s) (ps : Prime s)
    (u : C.ideal = FiberEquation.curve v 67 f)
    (r : G.ideal = FiberEquation.curve v 6 s) (w : Lift.MeetsAway C G)
    (sm : SmoothFiber.SmoothProper v 6 s) (g : HasGenus (curveMap v 6 s) 1) :
    UniformRectangles i C G := by
  obtain ⟨_,h⟩ := geometry G r sm g
  exact uniform_rectangles w h (uniform_powers i p a b ps u r w)

end
end EPI.Incidence.Coble.TwoWeights.Branch
