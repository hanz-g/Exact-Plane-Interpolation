import EPIPaperICobleSecondNativeExceptionalFibreCover

/-! On the fixed schematic exceptional fibre, the preimage of the
opposite genuine degree-one chart is the principal open of the
literal reduced native ratio. This is local to one affine-base Rees. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart

open AlgebraicGeometry CategoryTheory BiranII
open scoped AlgebraicGeometry
universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (t s : actualReesIndex I)

theorem nativeExceptionalFibreChart_preimage_other_isRatio :
    nativeExceptionalFibreChart I t ⁻¹ᵁ
        (@Scheme.Hom.opensRange _ _ (nativeExceptionalFibreChart I s)
          (nativeExceptionalFibreChart_openImmersion I s)) =
      PrimeSpectrum.basicOpen (nativeExceptionalChartQuotient I t (reesChartRatio I t s)) := by
  let B := actualReesChart I t
  let C := nativeExceptionalChartRing I t
  let qR : B →+* C := nativeExceptionalChartQuotient I t
  let q := Spec.map (CommRingCat.ofHom qR)
  let X := Proj (reesAlgebra.grade I)
  let p := nativeExceptionalFibreToProj I
  let f := nativeExceptionalFibreChart I t
  let j := ambientNativeChartArrow I t
  let V : X.Opens := Proj.basicOpen (reesAlgebra.grade I) (actualReesMonomial I s)
  let U : (NativeExceptionalFibre I).Opens :=
    @Scheme.Hom.opensRange _ _ (nativeExceptionalFibreChart I s)
      (nativeExceptionalFibreChart_openImmersion I s)
  have hU : U = p ⁻¹ᵁ V :=
    TopologicalSpace.Opens.ext (nativeExceptionalFibreChart_range I s)
  have hV : j ⁻¹ᵁ V = PrimeSpectrum.basicOpen (reesChartRatio I t s) :=
    reesChartPreimage_isRatio I t s
  have hq : q ⁻¹ᵁ PrimeSpectrum.basicOpen (reesChartRatio I t s) =
      PrimeSpectrum.basicOpen (qR (reesChartRatio I t s)) :=
    SpecMap_preimage_basicOpen (CommRingCat.ofHom qR) (reesChartRatio I t s)
  change f ⁻¹ᵁ U = PrimeSpectrum.basicOpen (qR (reesChartRatio I t s))
  have hMid : f ⁻¹ᵁ U = q ⁻¹ᵁ PrimeSpectrum.basicOpen (reesChartRatio I t s) := by
    calc
      _ = f ⁻¹ᵁ (p ⁻¹ᵁ V) := congrArg (fun W : (NativeExceptionalFibre I).Opens => f ⁻¹ᵁ W) hU
      _ = (f ≫ p) ⁻¹ᵁ V := (Scheme.Hom.comp_preimage f p V).symm
      _ = (q ≫ j) ⁻¹ᵁ V := congrArg
        (fun k : Spec (CommRingCat.of C) ⟶ X => k ⁻¹ᵁ V) (nativeExceptionalFibreChart_proj I t)
      _ = q ⁻¹ᵁ (j ⁻¹ᵁ V) := Scheme.Hom.comp_preimage q j V
      _ = q ⁻¹ᵁ PrimeSpectrum.basicOpen (reesChartRatio I t s) :=
        congrArg (fun W : (Spec (CommRingCat.of B)).Opens => q ⁻¹ᵁ W) hV
  exact Eq.trans hMid hq

end EPIPaperI.CobleSecondBlowupChart
