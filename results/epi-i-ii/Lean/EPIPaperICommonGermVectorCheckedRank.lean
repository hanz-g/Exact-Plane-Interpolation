import EPIPaperICommonGermVectorCheckWhole
import EPIEllipticBinaryUniformSquare

/-! Reduction of both actual ranks and the top quotient in Proposition 5.1 to the two explicit finite comparisons. -/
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

include u g q in
theorem FrameAt.checked_rank (p : b.Parameter)
    (y : RangeData D m a (n+1) w) (l : FullInterval D m) (j : StrongInterval D m)
    (e : ∀ H A, ∀ B : RegularPeriod τ₀ n, b.Check S (height D (n+1)) H A B)
    (f : ∀ H A, ∀ B : RegularPeriod τ₁ (n+1), b.Check S (height D (n+1)) H A B) :
    EllipticConclusion i R D C a (n+1) w := by
  have h := (y.powers l.1).2
  have L := height_gt D (n+1)
  have z := y.profile.squares
  have z₁ : 0 < ((n+1:ℕ):ℤ)-2*(EPI.Mixed.numbers D).x := by
    rw [Nat.cast_add_one]
    exact z.large.height
  have e₀ := j.regular τ₀ ((Nat.cast_le.mpr (Nat.le_succ n)).trans y.cap)
  have e₁ := j.regular τ₁ y.cap
  have s := (b.tate_check (S:=S) (by omega : 0 < n) z.small.height e₀
    (d:=height D (n+1)) (by omega)).mpr (e _ _ e₀)
  have t := (b.tate_check (S:=S) (Nat.succ_pos n) z₁ e₁
    (d:=height D (n+1)) (by omega)).mpr (f _ _ e₁)
  exact b.tate_rank u g q p y l le_rfl s t

end
end EPI.Incidence.Coble.TwoWeights.Branch
