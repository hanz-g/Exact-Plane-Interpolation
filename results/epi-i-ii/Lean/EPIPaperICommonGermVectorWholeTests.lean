import EPIPaperICommonGermVectorWhole

/-! An exact test on the original lattice line, including every section of the symmetric power. -/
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

open RelativeExceptional TauCeti.AlgebraicGeometry
open EPI.Elliptic.Binary

omit [CharZero k] in
theorem FrameAt.whole_tate_iff (p : Nonnegative D) : b.TateRows S n d τ ↔
  ∃ (a g : PowerSeries S) (Z : Fin 2 → ℤ → LaurentSeries k),
    PowerSeries.constantCoeff a ≠ 0 ∧ PowerSeries.constantCoeff g ≠ 0 ∧
    SectionRule (EPI.Elliptic.Binary.step n ((n:ℤ)-2*(EPI.Mixed.numbers D).x)) Z ∧ Z ≠ 0 ∧
    let U  := EPI.Elliptic.Binary.wave (n:=1) 1 τ.root Z
    ∀ x, ∃ y ∈ baseSpan τ S n,
      Truncated d a (extendAt S g (U 0)) (extendAt S g (U 1))
        (overRows S (germRows (M:=conormalBundle G.cartier) (L:=onCurve G (Lattice.whole i D)) t
          (b.actualWholeThetaChart p) b.atP n x)) y := by
  apply exists_congr
  intro a
  apply exists_congr
  intro g
  apply exists_congr
  intro Z
  refine and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  let U := EPI.Elliptic.Binary.wave (n:=1) 1 τ.root Z
  exact b.whole_iff p n (fun row => ∃ y ∈ baseSpan τ S n,
    Truncated d a (extendAt S g (U 0)) (extendAt S g (U 1))
      (overRows S row) y)

end
end EPI.Incidence.Coble.TwoWeights.Branch
