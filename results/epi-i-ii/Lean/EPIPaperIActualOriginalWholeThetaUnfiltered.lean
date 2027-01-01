import EPIPaperIActualSignedWholeClassDegreeBridge
import EPIPaperIActualWeightedCoefficientLineMap
import EPIPaperICommonGermSampleOnce
import EPIPaperICommonSymmetricFrameIso

/-! The actual theta tests in Paper I use a nonnegative D. Here the
ordered fixed exceptional insertion has an empty roster, so its
composition with the native whole-class comparison is an isomorphism
before restriction. Transport the *entire* unfiltered native sections
and every original Taylor coefficient in the same FrameAt, retaining
the original trace point and extension row. No such surjectivity is
asserted for an arbitrary signed residual T. -/
namespace EPI.Incidence.Coble.TwoWeights.Branch
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter BlowBase Hartogs RelativeExceptional Cusp
open EPI.ActualNormalConnecting
open BinaryFrame
open TauCeti EPI.NativeSymmetricLineSheaf
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over overClosed BinaryFrame.row_coherent
universe u
variable {K : Type u} [Field K] {v : Ten → K × K}

theorem actual_nonnegative_whole_insertion_isIso (i : Function.Injective v) (D : Div)
    (p : Nonnegative D) : IsIso (actualSignedWholeInsertion i D p.1) := by
  have h0 : actualNegativeRoster D = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j hj
    have h := List.count_pos_iff.mpr hj
    rw [actual_negative_roster_count] at h
    have hj' := p.2 j
    omega
  let d := separate i
  let L := markedLine d D
  have hList (l : List Ten) (h : l = []) : IsIso (actualFixedLineListInsertion d l L) := by
    subst l
    change IsIso (𝟙 L.obj)
    infer_instance
  let _ : IsIso (actualSignedMarkedLineInsertion d D) := hList _ h0
  unfold actualSignedWholeInsertion
  infer_instance

variable {A : Div}
def actualNonnegativeWholeCurveIso (i : Function.Injective v)
    (G : Realized K (strict v A)) (D : Div) (p : Nonnegative D) :
    (onCurve G (markedLine (separate i) D)).obj ≅ (onCurve G (Lattice.whole i D)).obj :=
  (Scheme.Modules.pullback G.ideal.subschemeι).mapIso
    (@asIso _ _ _ _ (actualSignedWholeInsertion i D p.1)
      (actual_nonnegative_whole_insertion_isIso i D p))

variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
  {i : Function.Injective v} {t : AtTrace (K:=K) (traceIdeal G C.ideal) K}
  {R : G.rows} {D : Div}

def FrameAt.actualWholeThetaChart (b : FrameAt i t R D) (p : Nonnegative D) :
    BinaryFrame.Chart R.i R.p (onCurve G (Lattice.whole i D)).obj where
  domain := b.chart.domain
  affine := b.chart.affine
  pair := b.chart.pair
  good := b.chart.good
  twist := b.chart.twist.via (actualNonnegativeWholeCurveIso i G D p)

def actualWholeThetaPowerIso (i : Function.Injective v) (R : G.rows) (D : Div)
    (p : Nonnegative D) (n : ℕ) :
    symPow R.E n ⊗ (onCurve G (markedLine (separate i) D)).obj ≅
      symPow R.E n ⊗ (onCurve G (Lattice.whole i D)).obj :=
  (tensorLeft (symPow R.E n)).mapIso (actualNonnegativeWholeCurveIso i G D p)

theorem actual_whole_theta_power_sections_bijective (i : Function.Injective v) (R : G.rows)
    (D : Div) (p : Nonnegative D) (n : ℕ) :
    Function.Bijective ((symPow R.E n ◁
      (Scheme.Modules.pullback G.ideal.subschemeι).map
        (actualSignedWholeInsertion i D p.1)).app ⊤) :=
  ConcreteCategory.bijective_of_isIso ((actualWholeThetaPowerIso i R D p n).hom.app ⊤)

theorem FrameAt.actual_whole_unfiltered_readback (b : FrameAt i t R D) (p : Nonnegative D)
    (n : ℕ) (s : fullPower i R D n) :
    germRows (M:=conormalBundle G.cartier) (L:=onCurve G (Lattice.whole i D)) t
      (b.actualWholeThetaChart p) b.atP n
      ((symPow R.E n ◁ (Scheme.Modules.pullback G.ideal.subschemeι).map
        (actualSignedWholeInsertion i D p.1)).app ⊤ s) = b.unfiltered n s := by
  let e := actualNonnegativeWholeCurveIso i G D p
  let E := b.chart.twist.via e
  have h := actual_coefficient_line_map_coords e.hom b.chart.affine b.chart.pair
    b.chart.twist E rfl s
  funext k
  change t.taylor b.atP (BinaryFrame.coords b.chart.affine b.chart.pair E
      ((symPow R.E n ◁ e.hom).app ⊤ s) k) =
    t.taylor b.atP (BinaryFrame.coords b.chart.affine b.chart.pair b.chart.twist s k)
  exact congrArg (fun x : Fin (n+1) → Γ(G.ideal.subscheme,b.chart.domain) =>
    t.taylor b.atP (x k)) h

end
end EPI.Incidence.Coble.TwoWeights.Branch
