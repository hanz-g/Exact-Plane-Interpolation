import EPIPaperICommonApplicationSimpleSlow
import EPIEllipticExtensionRecoverMark

/-! A comparison of the unmarked slow bundle suffices. Both the mark and the quotient comparison are forced after scalar normalization. -/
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

open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry


theorem MarkedRows.recover_slow (N : A.G.rows) (n : A.G.cls N ≠ 0)
    {M : A.G.ideal.subscheme.Modules} (S : ExtRow (unitLine A.G.ideal.subscheme) M)
    (e : N.E ≅ S.E) :
    ∃! g : N.E ≅ S.E, N.i ≫ g.hom = S.i ∧
      ∃! f : conormal A.G.ideal ≅ M, g.hom ≫ S.p = N.p ≫ f.hom := by
  obtain ⟨con,_⟩ := A.slow_data
  obtain ⟨_,h⟩ := A.genusS
  let L := conormalBundle A.G.cartier
  have b := @ExtRow.unit_dims K _ A.G.ideal.subscheme (overClosed K A.G.ideal)
    (Disk.curve_proper A.G) A.smoothS con h
  exact ExtRow.recover_mark N S (A.section_slow N n).2.2.2
    (ExtRow.no_return (F:=L.tensorRightDualEquivalence) (LineExtension.trivialization L) N
      b.1 (LineExtension.rigid L A.G.rigid)
      (fun k => n ((classify_conormal A.G.cartier).2.2 N |>.mpr k))) e

end
end EPI.Incidence.Coble.TwoWeights.Applications
