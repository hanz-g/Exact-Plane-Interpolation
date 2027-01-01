import EPIPaperICommonApplicationOriginalBothMarks
import EPIPaperIActualOriginalGentleGenericConormal

/-! Transport a chosen closed fibre square along equality of the defining ideals. The conormal isomorphism stays on the transported projection. -/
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

open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic.Scalar TopologicalSpace
variable {a : ℤ} {n : ℕ} {w : ℝ}
open ActualSecondGeometry
open ModifiedCentre (gentleStrict)
open Thickness (baseMap diskMap SmoothingData)
open CurveEuler (curveMap)
open SpecialUnion (oldIdeal gentleJoin)
open SectionCurve (SamePair)
open EPI.ActualNormalConnecting (conormalBundle)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff)

theorem transport_conormal {Z Y T B : Scheme.{u}} {I J : Z.IdealSheafData}
    (e : I = J) (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (l : Z ⟶ T) (π : Y ⟶ B) (r : T ⟶ B) (M : InvertibleSheaf Y)
    (q : I.subscheme ⟶ Y) (s : IsPullback q (I.subschemeι ≫ l) π r)
    (j : mk ((InvertibleSheaf.pullback q).obj M) = mk (conormalBundle hI)) :
    ∃ q' : J.subscheme ⟶ Y, IsPullback q' (J.subschemeι ≫ l) π r ∧
      Nonempty ((AlgebraicGeometry.Scheme.Modules.pullback q').obj M.obj ≅
        (conormalBundle hJ).obj) := by
  subst J
  exact ⟨q,s,mk_eq_mk_iff.mp j⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
