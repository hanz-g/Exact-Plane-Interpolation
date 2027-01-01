import EPIPaperICobleSecondNativeExceptionalChartRestriction
import EPIPaperISexticOriginalCobleDVRSecondGlobalWAffineOverGamma

/-! On the genuinely glued original second Rees, the exceptional chart
from a smaller actual first affine agrees with the chart from the larger
affine after the native section restriction. Thus comparisons can be
made in one common physical smaller affine, without choosing a new W. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U

abbrev originalCobleDVRSecondGlobalWNativeChart
    (U : (Y K v).affineOpens) (t : actualReesIndex (I K v U)) :
    Spec (CommRingCat.of (nativeExceptionalChartRing (I K v U) t)) ⟶
      OriginalCobleDVRSecondGlobalExceptionalOverGamma K v :=
  nativeExceptionalFibreChart (I K v U) t ≫ originalCobleDVRSecondNativeExceptionalToGlobalW K v U

private abbrev ρ {U V : (Y K v).affineOpens} (h : V≤U) :=
  (originalCobleDVRSecondAffineRestriction K v h).hom

def originalCobleDVRSecondGlobalWNativeChartRestriction
    {U V : (Y K v).affineOpens} (h : V≤U)
    (t : actualReesIndex (I K v U)) (s : actualReesIndex (I K v V))
    (ht : ρ K v h t.val=s.val) :
    nativeExceptionalChartRing (I K v U) t →+* nativeExceptionalChartRing (I K v V) s :=
  nativeExceptionalChartRestriction (ρ K v h) (I K v U) (I K v V)
    (originalCobleDVRSecondCentre_restriction_eq K v h).le t s ht

theorem originalCobleDVRSecondGlobalW_native_chart_restriction
    {U V : (Y K v).affineOpens} (h : V≤U)
    (t : actualReesIndex (I K v U)) (s : actualReesIndex (I K v V))
    (ht : ρ K v h t.val=s.val) :
    Spec.map (CommRingCat.ofHom (originalCobleDVRSecondGlobalWNativeChartRestriction K v h t s ht)) ≫
      originalCobleDVRSecondGlobalWNativeChart K v U t =
    originalCobleDVRSecondGlobalWNativeChart K v V s := by
  let ι := originalCobleDVRSecondGlobalWToSecond K v
  let Uc := originalCobleDVRSecondGlobalReesChart K v U
  let Vc := originalCobleDVRSecondGlobalReesChart K v V
  let nU := originalCobleDVRSecondNativeExceptionalToGlobalW K v U
  let nV := originalCobleDVRSecondNativeExceptionalToGlobalW K v V
  let pU := nativeExceptionalFibreToProj (I K v U)
  let pV := nativeExceptionalFibreToProj (I K v V)
  let aU := nativeExceptionalFibreChart (I K v U) t
  let aV := nativeExceptionalFibreChart (I K v V) s
  let T := originalCobleDVRSecondNativeAffineReesTransition K v h
  let r := Spec.map (CommRingCat.ofHom (originalCobleDVRSecondGlobalWNativeChartRestriction K v h t s ht))
  have hU : pU≫Uc=nU≫ι := (originalCobleDVRSecondNativeExceptionalToGlobalW_cartesian K v U).w
  have hV : pV≫Vc=nV≫ι := (originalCobleDVRSecondNativeExceptionalToGlobalW_cartesian K v V).w
  have hglue : T≫Uc=Vc := colimit.w (originalCobleDVRSecondGlobalReesData K v).functor (homOfLE h : V ⟶ U)
  have hlocal : r≫aU≫pU=aV≫pV≫T :=
    nativeExceptionalChartRestriction_proj (ρ K v h) (I K v U) (I K v V)
      (originalCobleDVRSecondCentre_restriction_eq K v h).le t s ht
      (originalCobleDVRSecondNativeAffineReesGradedMap_relevant K v h)
  let _ : IsClosedImmersion (originalCobleDVRSecondCenterInclusion K v) :=
    originalCobleDVRSecondCenter_isClosedImmersion K v
  let _ : Mono ι := inferInstanceAs (Mono (pullback.fst
    (originalCobleDVRSecondGlobalProjection K v) (originalCobleDVRSecondCenterInclusion K v)))
  apply (cancel_mono ι).mp
  change (r≫aU≫nU)≫ι = (aV≫nV)≫ι
  calc
    _ = (r≫aU≫pU)≫Uc := by simp only [Category.assoc, hU]
    _ = (aV≫pV≫T)≫Uc := congrArg (fun z => z≫Uc) hlocal
    _ = _ := by simp only [Category.assoc,hglue,hV]

end EPIPaperISexticProj.E0AlgebraicSpecialization
