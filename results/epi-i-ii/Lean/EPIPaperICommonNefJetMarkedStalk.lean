import EPIPaperICommonApplicationSectionNine

/-! The local ring of the projective plane at a mark, with the coordinate map on the affine chart. -/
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

theorem mark_maximal : (markedIdeal p).IsMaximal := by
  rw [← actual_original_mark_eval_kernel]
  exact RingHom.ker_isMaximal_of_surjective _ fun a => ⟨MvPolynomial.C a,MvPolynomial.eval_C a⟩

attribute [local instance] mark_maximal xZeroParameterization_isOpenImmersion

def affineMark : PrimeSpectrum (EPIOneMarkedRees.R K) := ⟨markedIdeal p,inferInstance⟩

def projectiveMark : Proj (planeGrading K) := xZeroParameterization K (affineMark p)

abbrev ringAt : Type u :=
  (Proj (planeGrading K)).presheaf.stalk (projectiveMark p)

def openStalk {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (x : X) :
    X.presheaf.stalk x ≃+* Y.presheaf.stalk (f x) :=
  (asIso (f.stalkMap x)).symm.commRingCatIsoToRingEquiv

def chartIso : Localization.AtPrime (markedIdeal p) ≃+* ringAt p :=
  (StructureSheaf.stalkIso _ (affineMark p)).toRingEquiv.trans
    (openStalk (xZeroParameterization K) (affineMark p))

def germMap : EPIOneMarkedRees.R K →+* ringAt p :=
  (chartIso p).toRingHom.comp (algebraMap _ _)

abbrev chartAlgebra : Algebra (EPIOneMarkedRees.R K) (ringAt p) := (germMap p).toAlgebra

attribute [local instance] chartAlgebra

theorem stalk_localizes : IsLocalization.AtPrime (ringAt p) (markedIdeal p) := by
  let z : Localization.AtPrime (markedIdeal p) ≃ₐ[EPIOneMarkedRees.R K] ringAt p :=
    AlgEquiv.ofCommutes (chartIso p) (fun _ => rfl)
  exact IsLocalization.isLocalization_of_algEquiv (markedIdeal p).primeCompl z


end
end EPI.Incidence.Coble.GeometricNef
