import EPIPaperICommonGermVectorMovingSheet

/-! Two finite interpolation tests in arbitrary coordinates suffice for all four slow ranks. -/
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
open CurveEuler (HasGenus)
variable [IsIntegral G.ideal.subscheme] [SmoothOfRelativeDimension 1 (G.ideal.subscheme ↘ Spec (.of K))]
    (u : Lift.MeetsAway C G) (g : HasGenus (G.ideal.subscheme ↘ Spec (.of K)) 1)
    (q : Nonnegative D)


open EPI.Elliptic.Binary


def FrameAt.VariableTest (z : Nonnegative D) (c : ℕ) : Prop :=
  ∃ (k S : Type u) (_ : Field k) (_ : CharZero k) (_ : Field S)
    (_ : Algebra K S) (_ : Algebra (LaurentSeries k) S) (τ₀ τ₁ : Torus k D),
    (∀ H A, ∀ B : RegularPeriod τ₀ (c-1), b.MovingEquations S (height D c) z H A B) ∧
    (∀ H A, ∀ B : RegularPeriod τ₁ c, b.MovingEquations S (height D c) z H A B)

include u g q in
theorem FrameAt.variable_rank (p : b.Parameter)
    (y : RangeData D m a c w) (l : FullInterval D m) (j : StrongInterval D m)
    (A : b.VariableTest q c) : EllipticConclusion i R D C a c w := by
  have t := (y.powers l.1).2
  cases c with
  | zero => omega
  | succ n =>
    obtain ⟨k,S,_,_,_,_,_,τ₀,τ₁,e,f⟩ := A
    have r := y.profile.squares
    have L := height_gt D (n+1)
    have T := r.small.height
    have a : 0 < height D (n+1) := by omega
    have e₀ := j.regular τ₀ ((Nat.cast_le.mpr (Nat.le_succ n)).trans y.cap)
    have e₁ := j.regular τ₁ y.cap
    exact b.moving_ranks u g q p y l
      (b.moving_sheet r.small (by omega) a (by omega) e₀ (e _ _ e₀))
      (b.moving_sheet r.large (Nat.succ_pos n) a (by omega) e₁ (f _ _ e₁))

end
end EPI.Incidence.Coble.TwoWeights.Branch
