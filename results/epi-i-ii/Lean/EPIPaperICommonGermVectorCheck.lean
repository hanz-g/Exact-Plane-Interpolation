import EPIPaperICommonGermVectorFixed

/-! On the actual slow restriction the test now involves just two common frame units and explicit equalities. -/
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

open EPI.Elliptic.Binary
variable (p : 0 < n) (h : 0 < (n:ℤ)-2*(EPI.Mixed.numbers D).x) (J : RegularPeriod τ n)

def FrameAt.Check (S : Type u) [Field S] [Algebra K S] [Algebra (LaurentSeries k) S]
    (d : ℕ) (p : 0 < n) (h : 0 < (n:ℤ)-2*(EPI.Mixed.numbers D).x)
    (J : RegularPeriod τ n) : Prop :=
  ∃ (a g : PowerSeries S),
    PowerSeries.constantCoeff a ≠ 0 ∧ PowerSeries.constantCoeff g ≠ 0 ∧
    let U := markedWave τ.pointRoot (EPI.Elliptic.Binary.step n ((n:ℤ)-2*(EPI.Mixed.numbers D).x))
    ∀ x, Suffix τ p h J d (aligned a (extendAt S g (U 0)) (extendAt S g (U 1))
      (overRows S (b.unfiltered n x)))

theorem FrameAt.tate_check (l : ((n:ℤ)+1)/2-(EPI.Mixed.numbers D).x ≤ d) :
    b.TateRows S n d τ ↔ b.Check S d p h J := by
  rw [b.tate_fixed p h]
  apply exists_congr
  intro a
  apply exists_congr
  intro g
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  apply forall_congr'
  intro x
  exact suffix_iff τ p h J l

end
end EPI.Incidence.Coble.TwoWeights.Branch
