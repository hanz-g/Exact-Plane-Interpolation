import EPIPaperISexticOriginalCobleDVRActualGammaAFrameCoeffScalar
import EPIPaperISexticOriginalCobleDVRActualGammaATranslatedFiniteEulerProjection

/-! The same actual coefficient iso over Γ_A is forced to preserve the
actual K action and every chosen native frame coefficient. In particular
the Euler shear coefficient really is (X/Z)^2 in SrcA. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualTranslatedEulerCechArc K (1 : K)
private abbrev D := OriginalCobleDVRActualGammaATranslatedEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaATranslatedFrameUnitOpen K A
private abbrev C (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
private abbrev a := originalCobleGammaConormalAChart K
private abbrev κ (A : D K) := originalCobleDVRSecondCentreActualKRing K (v K) (U K A)
private abbrev R := originalCobleActualGammaATranslatedFiniteEulerRing K (originalCobleActualGammaATranslatedFiniteEulerChart K)
private abbrev ψ := originalCobleActualGammaATranslatedFiniteEulerCoeff K (originalCobleActualGammaATranslatedFiniteEulerChart K)
private abbrev J (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev q (A : D K) := Ideal.Quotient.mk (J K A)

theorem originalCobleDVRActualGammaATranslatedFrameCoeff_actual_scalar_ring
    (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K A=a K) :
    CommRingCat.ofHom (κ K A)≫CommRingCat.ofHom e.toRingHom=
      CommRingCat.ofHom (algebraMap K (SrcA K)) :=
  gammaA_chart_scalar K (v K) (U K A) e he

theorem originalCobleDVRActualGammaATranslatedFrameCoeff_actual_scalar
    (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K A=a K) (c : K) :
    e (κ K A c)=algebraMap K (SrcA K) c :=
  RingHom.congr_fun (show e.toRingHom.comp (κ K A) = algebraMap K (SrcA K) from
    congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of (SrcA K) => f.hom)
      (originalCobleDVRActualGammaATranslatedFrameCoeff_actual_scalar_ring K A e he)) c

theorem originalCobleDVRActualGammaATranslatedFrameCoeff_actual_section
    (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K A=a K) (b : R K) :
    e (q K A (originalCobleDVRActualGammaATranslatedFrameUnitSection K A b))=ψ K b := by
  obtain ⟨e₀,h₀,hΓ⟩ := originalCobleDVRActualGammaATranslatedFrameUnitSection_original_coefficient_iso K A
  let _ : IsOpenImmersion (j K A) :=
    originalCobleDVRSecondCenterAffineChart_isOpenImmersion K (v K) (U K A)
  have hh : CommRingCat.ofHom e.toRingHom=CommRingCat.ofHom e₀.toRingHom :=
    Spec.map_injective ((cancel_mono (j K A)).mp (he.trans hΓ.symm))
  exact (ConcreteCategory.congr_hom hh (q K A (originalCobleDVRActualGammaATranslatedFrameUnitSection K A b))).trans (h₀ b)

theorem originalCobleDVRActualGammaATranslatedFrameCoeff_actual_delta
    (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K A=a K) :
    e (originalCobleDVRActualGammaATranslatedFiniteEulerDelta K A)=(aChartT K+1)^2 := by
  let y := originalCobleDVRActualGammaATranslatedFrameUnitSection K A A.y
  have hy : e (q K A y)=aChartT K :=
    (originalCobleDVRActualGammaATranslatedFrameCoeff_actual_section K A e he A.y).trans A.param
  change e (q K A ((y+1)^2))=_
  simp only [map_pow,map_add,map_one]
  exact congrArg (fun z : SrcA K => (z+1)^2) hy

end EPIPaperISexticProj.E0AlgebraicSpecialization
