import EPIPaperISexticOriginalCobleWNativeHomGeometry
import EPIActualNativeSignedProjComparedPulledFrameValue

/-! The canonical original W source frame, restricted to the same
native smaller Euler open, is the actual signed generator read through
the already fixed original old-J module comparison. This does not
touch the original W target or the construction of p_z. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualNativePullbackSections EPI.ActualSignedProjPulledFrames
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K))

private abbrev p_y := originalCobleDVRSecondWToBinaryGamma K v
private abbrev n (t : ℕ) : ℤ := -((20*t : ℕ) : ℤ)
private abbrev H (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private theorem cellBase (p : Cell.{u}) : C K v p_z p ≤ (p_y K v) ⁻¹ᵁ H K p.1.down := inf_le_left

set_option maxRecDepth 1400 in
theorem original_Coble_W_canonical_source_section_restrict_to_true_common_open
    (t : ℕ) (p : Cell.{u}) (T : (W K v).Opens) (hT : T ≤ C K v p_z p) :
    let M := A K v t
    let L := Proj.twistingSheaf (grade K) (n t)
    let U := H K p.1.down
    let i := originalCobleDVRSecondWBinaryLiteralDegreeOne K p.1.down
    let e := originalCobleDVRSecondWNativeSourceSignedIso K v t
    M.presheaf.map (homOfLE hT).op
      (ambientCompatibleFrameSection M (C K v p_z p) (sourceFrame K v p_z t p)) =
    e.inv.app T (actualNativePullSectionLE (p_y K v) L U T
      (hT.trans (cellBase K v p_z p))
      (Proj.twistingSheaf.epiThinChartGenerator (n t) (MvPolynomial.X p.1.down) i U le_rfl)) := by
  let f := p_y K v
  let U := H K p.1.down
  let L : (Proj (grade K)).Modules := Proj.twistingSheaf (grade K) (n t)
  let M := A K v t
  let V := C K v p_z p
  let i := originalCobleDVRSecondWBinaryLiteralDegreeOne K p.1.down
  let j : T ⟶ V := homOfLE hT
  let hV : V ≤ f ⁻¹ᵁ U := cellBase K v p_z p
  let e : M ≅ (pullback f).obj L := originalCobleDVRSecondWNativeSourceSignedIso K v t
  let s := Proj.twistingSheaf.epiThinChartGenerator (n t) (MvPolynomial.X p.1.down) i U le_rfl
  let x := actualNativePullSectionLE f L U V hV s
  have hv : ambientCompatibleFrameSection M V (sourceFrame K v p_z t p) = e.inv.app V x :=
    actual_signed_Proj_compared_pulled_frame_ambient_section_on_subopen
      (grade K) f (n t) M e i U le_rfl V hV
  have hn : M.presheaf.map j.op (e.inv.app V x) =
      e.inv.app T (((pullback f).obj L).presheaf.map j.op x) :=
    (ConcreteCategory.congr_hom (e.inv.mapPresheaf.naturality j.op) x).symm
  exact (congrArg (M.presheaf.map j.op).hom hv).trans
    (hn.trans (congrArg (e.inv.app T).hom (actualNativePullSectionLE_restrict_source f L U hV hT s)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
