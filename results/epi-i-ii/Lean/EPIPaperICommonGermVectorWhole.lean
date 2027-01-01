import EPIPaperICommonGermVectorMarked
import EPIPaperIActualOriginalWholeThetaUnfiltered

/-! Comparisons with the actual lattice restriction are equivalent on the entire unfiltered row space. -/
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

theorem FrameAt.whole_iff (p : Nonnegative D) (n : ℕ)
    (F : (Fin (n+1) → PowerSeries K) → Prop) :
    (∀ x, F (b.unfiltered n x)) ↔
    ∀ x, F (germRows (M:=conormalBundle G.cartier) (L:=onCurve G (Lattice.whole i D)) t
      (b.actualWholeThetaChart p) b.atP n x) := by
  constructor
  · intro h x
    obtain ⟨s,rfl⟩ := (actual_whole_theta_power_sections_bijective i R D p n).2 x
    exact (congrArg F (b.actual_whole_unfiltered_readback p n s)).mpr (h s)
  intro h x
  rw [← b.actual_whole_unfiltered_readback p]
  exact h _

end
end EPI.Incidence.Coble.TwoWeights.Branch
