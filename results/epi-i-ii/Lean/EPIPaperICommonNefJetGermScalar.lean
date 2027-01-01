import EPIPaperICommonNefJetTwistGerm

/-! The dehomogenized scalar is the actual sheaf germ in the framed chart. -/
namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal Cusp
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs BlowBase
open TwoWeights.Lattice
attribute [local instance] Hartogs.over MvPolynomial.gradedAlgebra
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)

variable {w : Ten → ℝ} {U : Set (Ten → ℝ)}

open Scheme.IdealSheafData TopologicalSpace Order
open EPI.PolynomialJet Bridge
variable {X : Scheme.{u}} {I J : X.IdealSheafData}

open TauCeti.AlgebraicGeometry (SchemeWeilDivisor CodimensionOnePoint)
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

open EPI.Ten.Nagata
variable {A : Div}
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open BiranII.OriginalSelectedPlaneHomogeneousSections
open EPI.CobleOriginalPlaneExactSquareEvaluation
open EPI.TenSmall EPI.Sextic
variable {d n : ℕ} {m : Ten → ℕ}
attribute [local instance] planeOver
open EPILinearEquivCokernelOfSquare
open EPI.Roster.Direct
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open BiranII.SelectedOriginalPlaneJetSite
variable (p : K × K)
attribute [local instance] mark_maximal chartAlgebra stalk_localizes
attribute [local instance] groundAt ground_tower
open EPIPaperI.CriticalProperRelativeTwistFrame


attribute [local instance] xZeroParameterization_isOpenImmersion

theorem germ_unfold (f : EPIOneMarkedRees.R K) :
    (xZeroParameterization K).stalkMap (affineMark p) (germMap p f) =
      (Spec (.of (EPIOneMarkedRees.R K))).presheaf.germ ⊤ (affineMark p) trivial
        ((Scheme.ΓSpecIso (.of _)).inv f) := by
  let a := affineMark p
  let b := openStalk (xZeroParameterization K) a
  change b.symm (b ((Spec.stalkIso (.of (EPIOneMarkedRees.R K)) a).inv
    (algebraMap (EPIOneMarkedRees.R K) (Localization.AtPrime a.asIdeal) f))) = _
  rw [RingEquiv.symm_apply_apply]
  have z := ConcreteCategory.congr_hom
    (Spec.algebraMap_stalkIso_inv (R := .of (EPIOneMarkedRees.R K)) (x:=a)) f
  simp only [ConcreteCategory.comp_apply] at z
  exact z

theorem scalar_germ (F : planeGrading K d) :
    (PlaneProj K).presheaf.germ _ _ (in_open p) (xZeroScalar K F) =
      germMap p (TauCeti.dehomogenize (R:=K) (0:Fin 3) F.val) := by
  apply (openStalk (xZeroParameterization K) (affineMark p)).symm.injective
  change (xZeroParameterization K).stalkMap (affineMark p) _ =
    (xZeroParameterization K).stalkMap (affineMark p) _
  rw [germ_unfold,← xZeroParameterization_appLE_true_frame_coefficient]
  exact ((xZeroParameterization K).germ_stalkMap_apply _ _ (in_open p) _).trans
    ((Spec (.of (EPIOneMarkedRees.R K))).presheaf.germ_res_apply
      (homOfLE (top_le_xZeroParameterization_preimage K)) _ trivial _).symm


end
end EPI.Incidence.Coble.GeometricNef
