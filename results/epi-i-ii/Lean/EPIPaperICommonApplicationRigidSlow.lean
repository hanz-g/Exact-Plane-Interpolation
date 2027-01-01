import EPIEllipticExtensionUnique
import EPIPaperICommonApplicationVariableData

/-! A single nonsplit slow row for the original smoothing determines all others with the subline fixed. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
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
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
open EPI.Mixed EPI.Elliptic EPI.Directional ShortContact
open Filter Topology BiranII BinaryFrame Module
open Disk Branch CentralJets
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
  {X : Actual v fast f} {Y : Actual v slow s}
  {i : Function.Injective v} {D : Div} {P : Powers} {z : ℚ} {m : ℝ}
variable (A : MarkedRows v f s)

open EPI.Elliptic.Binary EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image


theorem MarkedRows.slow_rank [Infinite K] (o : OnOneSurface v f s) :
    Module.finrank K A.G.group = 1 := by
  obtain ⟨l⟩ := Hartogs.normal_coker A.i slow A.G
  exact l.finrank_eq.trans o.2.2.2.2.1

theorem MarkedRows.rigid_slow [Infinite K] (o : OnOneSurface v f s) :
    ∃ R : A.G.rows, A.G.cls R ≠ 0 ∧
    ∀ S : A.G.rows, A.G.cls S ≠ 0 →
      ∃! e : R.E ≅ S.E, ∃ a : conormal A.G.ideal ≅ conormal A.G.ideal, R.Oriented S a e := by
  let _ := A.integralS
  have := Disk.curve_proper A.G
  have u := A.slow_rank o
  have : Nontrivial A.G.group := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank K A.G.group by omega)
  obtain ⟨x,z⟩ := exists_ne (0 : A.G.group)
  have b : A.G.cls (A.G.representative x) ≠ 0 := by rwa [A.G.cls_rep]
  exact ⟨_,b,fun S t => A.G.unique_nonsplit u _ S b t⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
