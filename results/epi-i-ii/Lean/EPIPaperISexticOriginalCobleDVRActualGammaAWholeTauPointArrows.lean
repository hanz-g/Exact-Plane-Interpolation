import EPIPaperISexticOriginalCobleDVRActualGammaAWholeTauPointData
import EPIPaperISexticOriginalCobleDVRActualGammaAReciprocalEulerProjection

/-! The actual finite and reciprocal local Euler maps, after the same
nonempty physical τ localization, are the corresponding actual binary
Proj points under the specified ordered ring maps. No equality of
points is inferred before the literal row-scale theorem. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev B (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev Q₀ (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev N (A : D K) (Q : Q₀ K A) := originalCobleDVRActualGammaAWholeTauRing K A Q
private abbrev L (A : D K) (Q : Q₀ K A) := OriginalCobleDVRActualGammaAWholeTauLocalization K A Q
private abbrev ℓ (A : D K) (Q : Q₀ K A) : N K A Q →+* L K A Q := algebraMap _ _
private abbrev j (A : D K) (Q : Q₀ K A) :=
  nativeExceptionalFibreChart (I K A) Q.t≫
    (originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K (v K) (U K A)).isoPullback.hom
private abbrev a (A : D K) (Q : Q₀ K A) := originalCobleDVRActualGammaAWholeTauDenseAccess K A Q
private abbrev e (A : D K) (Q : Q₀ K A) := (originalCobleDVRActualGammaAFiniteEulerPullbackIso K A Q).hom

theorem originalCobleDVRActualGammaAWholeTauPointRingMap_actual_arrow
    (A : D K) (Q : Q₀ K A) (s : actualReesIndex (I K A))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K (v K) (U K A) Q.t s) :
    Spec.map (CommRingCat.ofHom (ℓ K A Q))≫j K A Q≫R.E.hom =
      Spec.map (CommRingCat.ofHom (originalCobleDVRActualGammaAWholeTauPointRingMap K A Q s R))≫
        standardBinaryChartArrow (B K A) 0 := by
  let k := originalCobleDVRSecondWOrderedTauRingRead K (v K) (U K A) Q.t s R
  have hj : j K A Q≫R.E.hom=Spec.map (CommRingCat.ofHom k)≫standardBinaryChartArrow (B K A) 0 :=
    (Category.assoc _ _ _).trans
      (originalCobleDVRSecondWOrderedTauRingRead_actual_chart K (v K) (U K A) Q.t s R)
  rw [hj,← Spec.map_comp_assoc,← CommRingCat.ofHom_comp]
  rfl

theorem originalCobleDVRActualGammaAWholeTauPointArrow_finite
    (A : D K) (Q : Q₀ K A) :
    let _ : Algebra K (B K A) := (originalCobleDVRSecondCentreActualKRing K (v K) (U K A)).toAlgebra
    a K A Q≫originalCobleDVRActualGammaAFiniteEulerProjection K A Q =
      Spec.map (CommRingCat.ofHom (originalCobleDVRActualGammaAWholeTauPointRingMap K A Q Q.s Q.R))≫
        standardBinaryChartArrow (B K A) 0≫
          (standardBinaryEulerChangeIso (B K A) (originalCobleDVRActualGammaAFiniteEulerDelta K A)).hom≫
          standardBinaryScalarProjection K (B K A) := by
  let _ : Algebra K (B K A) := (originalCobleDVRSecondCentreActualKRing K (v K) (U K A)).toAlgebra
  let z := originalCobleDVRSecondW_localEulerProjection K (v K) (U K A) Q.t Q.s Q.R
    (originalCobleDVRActualGammaAFiniteEulerDelta K A)
  let F := (standardBinaryEulerChangeIso (B K A) (originalCobleDVRActualGammaAFiniteEulerDelta K A)).hom≫
    standardBinaryScalarProjection K (B K A)
  let k := Spec.map (CommRingCat.ofHom (ℓ K A Q))
  let b := Spec.map (CommRingCat.ofHom (originalCobleDVRActualGammaAWholeTauPointRingMap K A Q Q.s Q.R))
  have he : a K A Q≫e K A Q=k≫j K A Q :=
    originalCobleDVRActualGammaAWholeTauDenseAccess_to_native K A Q
  have he₀ : k≫j K A Q≫Q.R.E.hom=b≫standardBinaryChartArrow (B K A) 0 :=
    originalCobleDVRActualGammaAWholeTauPointRingMap_actual_arrow K A Q Q.s Q.R
  change a K A Q≫e K A Q≫z = b≫standardBinaryChartArrow (B K A) 0≫F
  calc
    _ = (a K A Q≫e K A Q)≫z := (Category.assoc _ _ _).symm
    _ = (k≫j K A Q)≫z := congrArg (·≫z) he
    _ = (k≫j K A Q≫Q.R.E.hom)≫F := by
      change (k≫j K A Q)≫Q.R.E.hom≫F=_
      simp only [F,Category.assoc]
    _ = (b≫standardBinaryChartArrow (B K A) 0)≫F := congrArg (·≫F) he₀
    _ = _ := Category.assoc _ _ _

theorem originalCobleDVRActualGammaAWholeTauPointArrow_reciprocal
    (A : D K) (Q : Q₀ K A) (P : OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q) :
    let _ : Algebra K (B K A) := (originalCobleDVRSecondCentreActualKRing K (v K) (U K A)).toAlgebra
    a K A Q≫originalCobleDVRActualGammaAReciprocalEulerProjection K A Q P =
      Spec.map (CommRingCat.ofHom (originalCobleDVRActualGammaAWholeTauPointRingMap K A Q P.s P.R))≫
        standardBinaryChartArrow (B K A) 0≫
          (standardBinaryAffineNormalizeIso (B K A) 1 0).hom≫
          (standardBinaryEulerInfinityChangeIso (B K A) (originalCobleDVRActualGammaAReciprocalEulerDelta K A)).hom≫
          standardBinaryScalarProjection K (B K A) := by
  let _ : Algebra K (B K A) := (originalCobleDVRSecondCentreActualKRing K (v K) (U K A)).toAlgebra
  let z := originalCobleDVRSecondW_axisEulerProjection K (v K) (U K A) Q.t P.s P.R
    1 0 (originalCobleDVRActualGammaAReciprocalEulerDelta K A) true
  let F := (standardBinaryAffineNormalizeIso (B K A) 1 0).hom≫
    (standardBinaryEulerInfinityChangeIso (B K A) (originalCobleDVRActualGammaAReciprocalEulerDelta K A)).hom≫
    standardBinaryScalarProjection K (B K A)
  let k := Spec.map (CommRingCat.ofHom (ℓ K A Q))
  let b := Spec.map (CommRingCat.ofHom (originalCobleDVRActualGammaAWholeTauPointRingMap K A Q P.s P.R))
  have he : a K A Q≫e K A Q=k≫j K A Q :=
    originalCobleDVRActualGammaAWholeTauDenseAccess_to_native K A Q
  have he₀ : k≫j K A Q≫P.R.E.hom=b≫standardBinaryChartArrow (B K A) 0 :=
    originalCobleDVRActualGammaAWholeTauPointRingMap_actual_arrow K A Q P.s P.R
  change a K A Q≫e K A Q≫z=b≫standardBinaryChartArrow (B K A) 0≫F
  calc
    _ = (a K A Q≫e K A Q)≫z := (Category.assoc _ _ _).symm
    _ = (k≫j K A Q)≫z := congrArg (·≫z) he
    _ = (k≫j K A Q≫P.R.E.hom)≫F := by
      change (k≫j K A Q)≫(P.R.E.hom≫(standardBinaryAffineNormalizeIso (B K A) 1 0).hom≫
        (standardBinaryEulerInfinityChangeIso (B K A) (originalCobleDVRActualGammaAReciprocalEulerDelta K A)).hom)≫
        standardBinaryScalarProjection K (B K A)=_
      simp only [F,Category.assoc]
    _ = (b≫standardBinaryChartArrow (B K A) 0)≫F := congrArg (·≫F) he₀
    _ = _ := Category.assoc _ _ _

end EPIPaperISexticProj.E0AlgebraicSpecialization
