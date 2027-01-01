import EPIEllipticExtensionEquivalent
import EPIPaperICommonApplicationSlowSections

/-! Three equivalent criteria on the actual original slow conormal row. -/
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

theorem MarkedRows.recognize_slow (N : A.G.rows) :
    (A.G.cls N ≠ 0 ↔ Subsingleton (Cohomology N.E 1)) ∧
    (A.G.cls N ≠ 0 ↔ Function.Bijective (cohomologyδ N.short 0 1 rfl)) ∧
    (A.G.cls N ≠ 0 ↔ Module.finrank K Γ(N.E,⊤) = 1) := by
  obtain ⟨con,u⟩ := A.slow_data
  let L := conormalBundle A.G.cartier
  obtain ⟨_,h⟩ := A.genusS
  have e : A.G.cls N ≠ 0 ↔ ¬ ∃ f : conormal A.G.ideal ⟶ N.E, f ≫ N.p = 𝟙 _ :=
    not_congr ((classify_conormal A.G.cartier).2.2 N)
  rw [e]
  exact @ExtRow.genus_one_tests K _ A.G.ideal.subscheme (overClosed K A.G.ideal)
    (conormal A.G.ideal) (Disk.curve_proper A.G) A.smoothS con h N (BinaryFrame.row_coherent A.G N) u
    (LineExtension.rigid L A.G.rigid)

end
end EPI.Incidence.Coble.TwoWeights.Applications
