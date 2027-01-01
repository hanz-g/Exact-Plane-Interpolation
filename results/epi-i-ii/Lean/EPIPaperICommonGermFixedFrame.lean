import EPIPaperICommonGermAtCrossing

/-! The frame is fixed before the degree, contact parameters and the two exponent lists. -/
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

open BinaryFrame
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v A)} {G : Realized K (strict v B)}
   (i : Function.Injective v) (t : AtTrace (K:=K) (traceIdeal G C.ideal) S)
   (R : G.rows) (D : Div)


structure FrameAt {C : Realized K (strict v A)} {G : Realized K (strict v B)}
    (i : Function.Injective v) (t : AtTrace (K:=K) (traceIdeal G C.ideal) S)
    (R : G.rows) (D : Div) where
  chart : BinaryFrame.Chart R.i R.p (onCurve G (markedLine (separate i) D)).obj
  atP : t.g (IsLocalRing.closedPoint (PowerSeries S)) ∈ chart.domain

theorem exists_frame : Nonempty (FrameAt i t R D) := by
  have e : t.g (IsLocalRing.closedPoint (PowerSeries S)) ∈ (⊤ : G.ideal.subscheme.Opens) := trivial
  obtain ⟨_,⟨B,rfl⟩,u,_⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    (BinaryFrame.cover (M:=conormalBundle G.cartier) R.short
      (onCurve G (markedLine (separate i) D))) e
  exact ⟨B,u⟩

abbrev level (C : Realized K (strict v A)) (p q c a m : ℕ) :=
  Wspace G R C.ideal (markedLine (separate i) D) p q c a m

variable {i t R D}
variable (b : FrameAt i t R D)

def FrameAt.rows (p q c a m : ℕ) :=
  (germRows (M:=conormalBundle G.cartier) (L:=onCurve G (markedLine (separate i) D)) t b.chart b.atP m).domRestrict (level i R D C p q c a m)

theorem FrameAt.inj [IsIntegral G.ideal.subscheme] (p q c a m : ℕ) :
    Function.Injective (b.rows p q c a m) := by
  have := Disk.curve_proper G
  have : QuasiSeparatedSpace G.ideal.subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (G.ideal.subscheme ↘ Spec (.of K))
  exact (germRows_injective (M:=conormalBundle G.cartier)
    (L:=onCurve G (markedLine (separate i) D)) t b.chart b.atP R.short m).comp
    (level i R D C p q c a m).subtype_injective

theorem FrameAt.vanish {p q c a m : ℕ}
    (x : level i R D C p q c a m) (j : Fin (m+1)) :
    PowerSeries.X ^ order p q c a j ∣ b.rows p q c a m x j := by
  have := Disk.curve_proper G
  have : QuasiSeparatedSpace G.ideal.subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (G.ideal.subscheme ↘ Spec (.of K))
  exact germRows_order (M:=conormalBundle G.cartier)
    (L:=onCurve G (markedLine (separate i) D)) t b.chart b.atP x j

end
end EPI.Incidence.Coble.TwoWeights.Branch
