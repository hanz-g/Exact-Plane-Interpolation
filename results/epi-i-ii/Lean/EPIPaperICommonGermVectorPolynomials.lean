import EPIPaperICommonGermVectorCheckedRank
import EPIEllipticBinaryTwoPolynomials

/-! In each degree take a finite basis of the original whole line on the curve, before any weight separation. -/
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

open RelativeExceptional TauCeti.AlgebraicGeometry

def FrameAt.Equations (S : Type u) [Field S] [Algebra K S] [Algebra (LaurentSeries k) S]
    (d : ℕ) (z : Nonnegative D) (p : 0 < n) (h : 0 < (n:ℤ)-2*(EPI.Mixed.numbers D).x)
    (J : RegularPeriod τ n) : Prop := by
  have := Disk.curve_proper G
  have := finite_globals (K:=K) (M:=conormalBundle G.cartier) R.short
    (onCurve G (Lattice.whole i D)) n
  exact PairTest τ S p h J d
    (germRows (M:=conormalBundle G.cartier) (L:=onCurve G (Lattice.whole i D)) t
      (b.actualWholeThetaChart z) b.atP n) (Module.finBasis K _)

theorem FrameAt.check_equations (z : Nonnegative D)
    (a : 0 < d) (l : ((n:ℤ)+1)/2-(EPI.Mixed.numbers D).x ≤ d) :
    b.Check S d p h J ↔ b.Equations S d z p h J := by
  have := Disk.curve_proper G
  have := finite_globals (K:=K) (M:=conormalBundle G.cartier) R.short
    (onCurve G (Lattice.whole i D)) n
  rw [b.check_whole p h J z]
  exact pair_iff τ p h J (germRows (M:=conormalBundle G.cartier) (L:=onCurve G (Lattice.whole i D))
    t (b.actualWholeThetaChart z) b.atP n) (Module.finBasis K _) a l

end
end EPI.Incidence.Coble.TwoWeights.Branch
