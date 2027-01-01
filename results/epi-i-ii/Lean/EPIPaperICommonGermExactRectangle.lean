import EPIPaperICommonGermExplicitCutoff

/-! Use just b−x+1 coefficients of each transverse row, with the same height for the two powers. No asymptotic agreement of germs is required. -/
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

def height (D : Div) (c : ℕ) := ((c:ℤ)-(EPI.Mixed.numbers D).x+1).toNat

theorem height_gt (D : Div) (c : ℕ) :
    (c:ℤ)-(EPI.Mixed.numbers D).x < height D c := by
  unfold height
  omega

include u g q in
theorem FrameAt.rectangle (p : b.Parameter)
    (y : RangeData D m a c w) (l : FullInterval D m)
    (j : height D c ≤ r) (e : b.Sheet S (c-1) r τ₀) (f : b.Sheet S c r τ₁) :
    EllipticConclusion i R D C a c w := by
  have c₀ := (y.powers l.1).2
  cases c with
  | zero => omega
  | succ n =>
    have d := (height_gt D (n+1)).trans_le (Int.ofNat_le.mpr j)
    have p₀ := b.cutoff u q (n:=n) (r:=r) p (by omega)
    have p₁ := b.cutoff u q p d
    have := y.low.trans y.high
    exact (slowUpper_iff u g q (Nat.succ_pos n) y).mp
      (b.real_ranks p₀ p₁ le_rfl le_rfl (by omega) e f l y)

end
end EPI.Incidence.Coble.TwoWeights.Branch
