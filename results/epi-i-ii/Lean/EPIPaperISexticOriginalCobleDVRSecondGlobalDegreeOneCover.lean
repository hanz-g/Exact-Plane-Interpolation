import EPIPaperISexticOriginalCobleDVRSecondGlobalPowerPrincipalChart
import EPIPaperICobleSecondNativeAllDegreeOneCover

/-! Compose the actual affine-base relative gluing cover with each
native degree-one Rees cover, without changing any chart morphism. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U

def originalCobleDVRSecondGlobalDegreeOneOpenCover :
    (OriginalCobleDVRSecondGlobalRees K v).OpenCover :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion)
    (Σ U : (F K v).affineOpens, actualReesIndex (I K v U))
    (fun z => Spec (CommRingCat.of (actualReesChart (I K v z.1) z.2)))
    (fun z => ambientNativeChartArrow (I K v z.1) z.2 ≫
      originalCobleDVRSecondGlobalReesChart K v z.1)
    (fun x => by
      obtain ⟨U,y,hy⟩ := (originalCobleDVRSecondGlobalReesData K v).cover.exists_eq x
      obtain ⟨t,z,hz⟩ := (nativeReesDegreeOneOpenCover (I K v U)).exists_eq y
      have h₁ : ambientNativeChartArrow (I K v U) t z = y := hz
      have h₂ : originalCobleDVRSecondGlobalReesChart K v U y = x := hy
      refine ⟨⟨U,t⟩,z,?_⟩
      exact (Scheme.Hom.comp_apply _ _ _).trans
        ((congrArg (fun w => originalCobleDVRSecondGlobalReesChart K v U w) h₁).trans h₂))
    (fun z => @IsOpenImmersion.comp _ _ _
      (ambientNativeChartArrow (I K v z.1) z.2)
      (originalCobleDVRSecondGlobalReesChart K v z.1)
      (nativeAmbientChart_isOpenImmersion (I K v z.1) z.2)
      (originalCobleDVRSecondGlobalReesChart_isOpenImmersion K v z.1))

end EPIPaperISexticProj.E0AlgebraicSpecialization
