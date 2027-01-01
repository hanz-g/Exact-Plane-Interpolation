import EPIPaperICommonGermRealWeights

/-! Compare unfiltered sections before choosing any powers or speed. These tests are unchanged when the speed varies. -/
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

def FrameAt.unfiltered (n : ℕ) :=
  germRows (M:=conormalBundle G.cartier) (L:=onCurve G (markedLine (separate i) D))
    t b.chart b.atP n

def FrameAt.Sheet (S : Type u) [Field S] [Algebra K S] [Algebra (LaurentSeries k) S]
    (n r : ℕ) (τ : Torus k D) : Prop :=
  ∃ a g : PowerSeries (PowerSeries S), LocalChange a g ∧
    ∀ x, τ.MatchesTo S n r (pullFrame n a g (overRows S (b.unfiltered n x)))

theorem FrameAt.sample {r : ℕ} (q : b.Sheet S n r τ) (L : Powers) (z : ℚ) :
    b.SampleAt S L z n r τ := by
  obtain ⟨a,g,h,e⟩ := q
  exact ⟨a,g,h,fun x => e x.val⟩

theorem FrameAt.separated [IsIntegral G.ideal.subscheme] (n : ℕ) :
    Function.Injective (b.unfiltered n) := by
  have := Disk.curve_proper G
  have : QuasiSeparatedSpace G.ideal.subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (G.ideal.subscheme ↘ Spec (.of K))
  exact germRows_injective (M:=conormalBundle G.cartier)
    (L:=onCurve G (markedLine (separate i) D)) t b.chart b.atP R.short n

end
end EPI.Incidence.Coble.TwoWeights.Branch
