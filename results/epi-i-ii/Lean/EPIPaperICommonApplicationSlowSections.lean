import EPIPaperICommonApplicationRigidSlow
import EPIEllipticExtensionGenusOne

/-! All sections of the actual nonsplit slow bundle come from the marked trivial subline. -/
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


theorem MarkedRows.slow_data :
    GeometricallyConnected (A.G.ideal.subscheme ↘ Spec (.of K)) ∧
    Module.finrank K (Cohomology (conormal A.G.ideal) 0) = 1 := by
  let _ := A.integralS
  let _ := A.smoothS
  let _ := Disk.curve_proper A.G
  obtain ⟨P⟩ := rational_trace A.meet
  have con : GeometricallyConnected (A.G.ideal.subscheme ↘ Spec (.of K)) :=
    TauCeti.geometricallyConnected_of_section P.base
  let L := conormalBundle A.G.cartier
  have d : L.eulerDegree K = 1 := by
    unfold L
    rw [Lattice.conormal A.i A.G Lattice.slow_nonneg]
    have e : Coble.norm slow = -1 := congrArg (fun x => x.2.1) FastCurve.numbers.2.2
    omega
  have r := line_rank P.base A.genusS L d (by norm_num)
  have u : Module.finrank K (Cohomology L.obj 0) = 1 := by
    rw [← finrank_cohomology_zero_eq_finrank_globalSections] at r
    omega
  exact ⟨con,u⟩

theorem MarkedRows.section_slow (N : A.G.rows) (n : A.G.cls N ≠ 0) :
    Subsingleton (Cohomology N.E 1) ∧ Function.Bijective (cohomologyδ N.short 0 1 rfl) ∧
    Function.Bijective (cohomologyMap N.i 0) ∧ Module.finrank K Γ(N.E,⊤) = 1 := by
  obtain ⟨con,u⟩ := A.slow_data
  let L := conormalBundle A.G.cartier
  obtain ⟨_,h⟩ := A.genusS
  exact @ExtRow.genus_one_extension K _ A.G.ideal.subscheme (overClosed K A.G.ideal)
    (conormal A.G.ideal) (Disk.curve_proper A.G) A.smoothS con h N (BinaryFrame.row_coherent A.G N) u
    (LineExtension.rigid L A.G.rigid) (fun f => n ((classify_conormal A.G.cartier).2.2 N |>.mpr f))

end
end EPI.Incidence.Coble.TwoWeights.Applications
