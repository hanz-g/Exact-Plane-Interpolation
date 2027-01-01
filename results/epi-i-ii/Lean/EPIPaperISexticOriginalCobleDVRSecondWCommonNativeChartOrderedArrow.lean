import EPIPaperISexticOriginalCobleDVRSecondWOrderedCommonTauRingRead
import EPIPaperISexticOriginalCobleDVRSecondWCommonNativeChartAccess

/-! The actual common native τ-chart leg into each physical W open,
followed by the chosen ordered binary isomorphism, is the literal
Spec map of the common physical ring read. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev ρ {U V : (Y K v).affineOpens} (h : V≤U) :=
  (originalCobleDVRSecondAffineRestriction K v h).hom

theorem originalCobleDVRSecondWCommonNativeChartLeg_ordered_binary
    {U V : (Y K v).affineOpens} (h : V≤U)
    (t s : actualReesIndex (I K v U)) (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s)
    (t' : actualReesIndex (I K v V)) (ht : ρ K v h t.val=t'.val) :
    originalCobleDVRSecondWCommonNativeChartLeg K v h t t' ht≫R.E.hom =
      Spec.map (CommRingCat.ofHom (originalCobleDVRSecondWOrderedCommonTauRingRead K v h t s R t' ht))≫
        standardBinaryChartArrow (D K v U) 0 := by
  let r := CommRingCat.ofHom (originalCobleDVRSecondGlobalWNativeChartRestriction K v h t t' ht)
  let j := originalCobleDVRSecondWLocalNativeChartAccess K v U t
  let k := CommRingCat.ofHom (originalCobleDVRSecondWOrderedTauRingRead K v U t s R)
  let a := standardBinaryChartArrow (D K v U) 0
  have hread : j≫R.E.hom=Spec.map k≫a :=
    originalCobleDVRSecondWOrderedTauRingRead_actual_chart K v U t s R
  calc
    _ = Spec.map r≫j≫R.E.hom := Category.assoc _ _ _
    _ = Spec.map r≫Spec.map k≫a := congrArg (fun z => Spec.map r≫z) hread
    _ = (Spec.map r≫Spec.map k)≫a := (Category.assoc _ _ _).symm
    _ = Spec.map (k≫r)≫a := congrArg (·≫a) (Spec.map_comp k r).symm
    _ = _ := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
