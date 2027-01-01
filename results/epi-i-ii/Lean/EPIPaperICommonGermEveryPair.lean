import EPIPaperICommonGermBothParameters

/-! Every realization of the linked pair uses the same curves as the finite tests. -/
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

open FiberEquation (curve)


def EveryPair (v : Ten → K × K) (f s : Bin K) : Prop :=
  ∀ (i : Function.Injective v) (C : Realized K (strict v fast)) (G : Realized K (strict v slow)),
    Actual v fast f → Actual v slow s → C.ideal = curve v 67 f → G.ideal = curve v 6 s →
    IsIntegral C.ideal.subscheme → IsIntegral G.ideal.subscheme → Lift.MeetsAway C G →
    SmoothOfRelativeDimension 1 (C.ideal.subscheme ↘ Spec (.of K)) ∧
    HasGenus (C.ideal.subscheme ↘ Spec (.of K)) 2 ∧
    SmoothOfRelativeDimension 1 (G.ideal.subscheme ↘ Spec (.of K)) ∧
    HasGenus (G.ideal.subscheme ↘ Spec (.of K)) 1 ∧
    UniformPowers i G C ∧ UniformRectangles i C G

theorem every_pair [IsAlgClosed K] [Infinite K]
    (p : MarkedMeet.Single v fast slow f s P) (pf : Prime f) (ps : Prime s)
    (sf : SmoothFiber.SmoothProper v 67 f) (ss : SmoothFiber.SmoothProper v 6 s)
    (a : HasGenus (curveMap v 67 f) 2) (b : HasGenus (curveMap v 6 s) 1) :
    EveryPair v f s := by
  intro i C G X Y u r _ _ w
  obtain ⟨q,g⟩ := geometry C u sf a
  obtain ⟨m,l⟩ := geometry G r ss b
  obtain ⟨j,k⟩ := both_parameters i p X Y pf ps u r w
  exact ⟨q,g,m,l,k,uniform_rectangles w l j⟩

end
end EPI.Incidence.Coble.TwoWeights.Branch
