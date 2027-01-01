import EPIPaperICommonLatticeCommon

/-! Remove the Euler hypothesis from the lower estimate of the slow rank test. -/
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

include u g q
theorem slow_euler (i : Function.Injective v) (R : G.rows) (c : ℕ) : eulerBound i R D c := by
  have h := Lattice.marked_rank i u.symm Lattice.slow_nonneg g R q c
  have d := congrArg (fun x => x.2.1) FastCurve.numbers.2.2
  change Coble.norm slow = -1 at d
  have w : (EPI.Mixed.numbers D).x = - pair D slow := rfl
  rw [d,neg_neg,mul_one,Nat.cast_one,sub_self,add_zero] at h
  unfold eulerBound
  rw [w,mul_neg,sub_neg_eq_add]
  exact h

theorem lower_slow (i : Function.Injective v) (R : G.rows) (p : 0 < c)
    (y : RangeData D m a c w) :
    (c:ℤ)-a-(EPI.Mixed.numbers D).x-EPI.Elliptic.loss a (EPI.Mixed.numbers D).x c w ≤
      (finrank K (slowSections i R D C a c w c) : ℤ) :=
  filtered_lower u p y (slow_euler u g q i R c)

theorem exact_slow (p : 0 < c) (y : RangeData D m a c w)
    (h : slowUpper i R D C a c w) :
    (finrank K (slowSections i R D C a c w c) : ℤ) =
      (c:ℤ)-a-(EPI.Mixed.numbers D).x-EPI.Elliptic.loss a (EPI.Mixed.numbers D).x c w :=
  h.2.antisymm (lower_slow u g q i R p y)

end
end EPI.Incidence.Coble.TwoWeights.Branch
