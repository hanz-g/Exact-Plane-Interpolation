import EPIPaperISexticOriginalCobleDVRActualGammaAFrameUnitSections
import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteEulerOrderedData
import EPIPaperISexticOriginalCobleDVRSecondWLocalEulerCartesian
import EPIPaperISexticOriginalCobleDVRSecondWLocalEulerCoefficient
import EPIPaperISexticOriginalCobleDVRSecondEulerGammaOverK

/-! The original whole Γ_A pullback has the actual Euler projection
from its specified ordered data, over precisely the original scalar.
This consumes a typed same-witness record instead of elaborating an
existential native Rees chart and both Cartesian squares at once. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIOneMarkedRees HomogeneousLocalization BiranII EPIPaperI.CobleSecondBlowupChart
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev C := originalCobleActualGammaAFiniteEulerChart K
private abbrev B := originalCobleActualGammaAFiniteEulerRing K (C K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev f (A : D K) := A.α*A.y
private abbrev U (A : D K) := originalCobleDVRCanonicalNativeGammaUnitAffineOpen K (v K) (C K).t (f K A)
private abbrev E (A : D K) := (originalCobleDVRCanonicalNativeGammaUnitSections K (v K) (C K).t (f K A)).hom.hom
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev a := originalCobleGammaConormalAChart K
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
private abbrev R (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A

abbrev originalCobleDVRActualGammaAFiniteEulerDelta (A : D K) :=
  Ideal.Quotient.mk (I K A) ((originalCobleDVRActualGammaAFrameUnitSection K A A.y)^2)

theorem originalCobleDVRActualGammaAFiniteEuler_base_change
    (A : D K) (Q : R K A) :
    IsPullback (pullback.fst (a K) (q K) ≫ Q.e.hom)
      (pullback.snd (a K) (q K)) (j K A) (q K) :=
  (IsPullback.of_hasPullback (a K) (q K)).of_iso (Iso.refl _) Q.e (Iso.refl _) (Iso.refl _)
    (Category.id_comp _).symm ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans Q.he.symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

def originalCobleDVRActualGammaAFiniteEulerPullbackIso
    (A : D K) (Q : R K A) : pullback (a K) (q K) ≅ pullback (j K A) (q K) :=
  (originalCobleDVRActualGammaAFiniteEuler_base_change K A Q).isoPullback

def originalCobleDVRActualGammaAFiniteEulerProjection
    (A : D K) (Q : R K A) : pullback (a K) (q K) ⟶ Proj (grade K) :=
  (originalCobleDVRActualGammaAFiniteEulerPullbackIso K A Q).hom ≫
    originalCobleDVRSecondW_localEulerProjection K (v K) (U K A) Q.t Q.s Q.R
      (originalCobleDVRActualGammaAFiniteEulerDelta K A)

theorem originalCobleDVRActualGammaAFiniteEuler_base_toK
    (A : D K) (Q : R K A) :
    Q.e.hom ≫ originalCobleDVRSecondCentreActualToK K (v K) (U K A) =
      a K ≫ originalCobleDVRSecondEulerGammaToK K (v K) := by
  let σ := CommRingCat.ofHom (PowerSeries.C : K →+* PowerSeries K)
  let b := originalCobleDVRSecondCenterInclusion K (v K) ≫
    originalCobleDVRFirstCoefficientProjection K (v K) ≫ Spec.map σ
  have h := originalCobleDVRSecondCentreActualToK_from_original_first K (v K) (U K A)
  exact (congrArg (fun z => Q.e.hom ≫ z) h).trans
    ((Category.assoc Q.e.hom (j K A) b).symm.trans (congrArg (fun z => z ≫ b) Q.he))

theorem originalCobleDVRActualGammaAFiniteEulerProjection_cartesian
    (A : D K) (Q : R K A) :
    IsPullback (originalCobleDVRActualGammaAFiniteEulerProjection K A Q) (pullback.fst (a K) (q K))
      (standardBinaryProjection K) (a K ≫ originalCobleDVRSecondEulerGammaToK K (v K)) := by
  let EΓ := originalCobleDVRActualGammaAFiniteEulerPullbackIso K A Q
  let hPB := originalCobleDVRActualGammaAFiniteEuler_base_change K A Q
  let δ := originalCobleDVRActualGammaAFiniteEulerDelta K A
  let z := originalCobleDVRSecondW_localEulerProjection K (v K) (U K A) Q.t Q.s Q.R δ
  have hz := originalCobleDVRSecondW_localEulerProjection_cartesian K (v K) (U K A) Q.t Q.s Q.R δ
  have h : IsPullback (EΓ.hom ≫ z) (pullback.fst (a K) (q K)) (standardBinaryProjection K)
      (Q.e.hom ≫ originalCobleDVRSecondCentreActualToK K (v K) (U K A)) :=
    hz.of_iso' EΓ (Iso.refl _) Q.e (Iso.refl _)
    (Category.comp_id _).symm hPB.isoPullback_hom_fst
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]) (by simp only [Iso.refl_hom, Category.comp_id])
  exact (congrArg (fun b => IsPullback (EΓ.hom ≫ z) (pullback.fst (a K) (q K))
    (standardBinaryProjection K) b) (originalCobleDVRActualGammaAFiniteEuler_base_toK K A Q)).mp h

end EPIPaperISexticProj.E0AlgebraicSpecialization
