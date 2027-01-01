import EPIPaperICommonNefJetFrameGerm

/-! The germ of X₀ᵈ freely generates the projective twisting stalk at each marked point. -/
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


theorem in_open : projectiveMark p ∈ XZeroOpen K :=
  top_le_xZeroParameterization_preimage K (show affineMark p ∈ (⊤ : (Spec (.of
    (EPIOneMarkedRees.R K))).Opens) from trivial)

abbrev twistAt (d : ℕ) : Type u := (Twist K d).presheaf.stalk (projectiveMark p)

def freeFrame (d : ℕ) : ringAt p ≃ₗ[ringAt p] twistAt p d :=
  LinearEquiv.ofBijective (frameMap (Twist K d) (in_open p) (xZeroFrame K d))
    (frame_bijective _ _ _ (by
      intro W l
      unfold xZeroFrame
      rw [Proj.res_toTwistingSheaf]
      exact (originalSubopenFrameLinearEquiv K d l).bijective))

theorem frame_value (d : ℕ) (a : Γ(PlaneProj K, XZeroOpen K)) :
    freeFrame p d ((PlaneProj K).presheaf.germ _ _ (in_open p) a) =
      (Twist K d).presheaf.germ _ _ (in_open p) (a • xZeroFrame K d) :=
  ((Twist K d).germ_smul _ _ (in_open p) _ _).symm


end
end EPI.Incidence.Coble.GeometricNef
