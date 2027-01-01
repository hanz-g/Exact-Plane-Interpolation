import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteEulerProjection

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
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev C (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
private abbrev a := originalCobleGammaConormalAChart K
private abbrev κ (A : D K) := originalCobleDVRSecondCentreActualKRing K (v K) (U K A)
private abbrev eΓ := originalCobleStrictTransformIsoSource K
private abbrev R := originalCobleActualGammaAFiniteEulerRing K (originalCobleActualGammaAFiniteEulerChart K)
private abbrev ψ := originalCobleActualGammaAFiniteEulerCoeff K (originalCobleActualGammaAFiniteEulerChart K)
private abbrev J (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev q (A : D K) := Ideal.Quotient.mk (J K A)

/-- The ground field action is forced by the map to Γ, for any arc and affine chart. -/
theorem gammaA_chart_scalar (w : Fin 10 → K × K) (V : (originalCobleDVRFirstGlued K w).affineOpens)
    (e : OriginalCobleDVRSecondCentreAffineRing K w V ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ originalCobleDVRSecondCenterAffineChart K w V = a K) :
    CommRingCat.ofHom (originalCobleDVRSecondCentreActualKRing K w V) ≫ CommRingCat.ofHom e.toRingHom =
      CommRingCat.ofHom (algebraMap K (SrcA K)) := by
  let g := originalCobleDVRSecondEulerGammaToK K w
  let j := originalCobleDVRSecondCenterAffineChart K w V
  have hj : originalCobleDVRSecondCentreActualToK K w V = j ≫ g :=
    originalCobleDVRSecondCentreActualToK_from_original_first K w V
  apply Spec.map_injective
  rw [Spec.map_comp]
  change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ originalCobleDVRSecondCentreActualToK K w V = _
  rw [hj, ← Category.assoc, show Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j = a K from he]
  have hq : literalSourceChartInclusion K 0 ≫ standardBinaryProjection K =
      Spec.map (CommRingCat.ofHom (algebraMap K (SrcA K))) :=
    Proj.awayι_toSpecCoeff _ (forms_grade K 0) (by decide : 0<6)
  have hg : g = (eΓ K).hom ≫ standardBinaryProjection K :=
    originalCobleDVRSecondEulerGammaToK_is_original_binary_coefficient K w
  rw [hg, ← Category.assoc]
  change ((literalSourceChartInclusion K 0 ≫ (eΓ K).inv) ≫ (eΓ K).hom) ≫ _ = _
  rw [Category.assoc (literalSourceChartInclusion K 0) (eΓ K).inv (eΓ K).hom, Iso.inv_hom_id, Category.comp_id]
  exact hq

theorem originalCobleDVRActualGammaAFrameCoeff_actual_scalar_ring
    (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K A=a K) :
    CommRingCat.ofHom (κ K A)≫CommRingCat.ofHom e.toRingHom=
      CommRingCat.ofHom (algebraMap K (SrcA K)) :=
  gammaA_chart_scalar K (v K) (U K A) e he

theorem originalCobleDVRActualGammaAFrameCoeff_actual_scalar
    (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K A=a K) (c : K) :
    e (κ K A c)=algebraMap K (SrcA K) c :=
  RingHom.congr_fun (show e.toRingHom.comp (κ K A) = algebraMap K (SrcA K) from
    congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of (SrcA K) => f.hom)
      (originalCobleDVRActualGammaAFrameCoeff_actual_scalar_ring K A e he)) c

theorem originalCobleDVRActualGammaAFrameCoeff_actual_section
    (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K A=a K) (b : R K) :
    e (q K A (originalCobleDVRActualGammaAFrameUnitSection K A b))=ψ K b := by
  obtain ⟨e₀,h₀,hΓ⟩ := originalCobleDVRActualGammaAFrameUnitSection_original_coefficient_iso K A
  let _ : IsOpenImmersion (j K A) :=
    originalCobleDVRSecondCenterAffineChart_isOpenImmersion K (v K) (U K A)
  have hh : CommRingCat.ofHom e.toRingHom=CommRingCat.ofHom e₀.toRingHom :=
    Spec.map_injective ((cancel_mono (j K A)).mp (he.trans hΓ.symm))
  exact (ConcreteCategory.congr_hom hh (q K A (originalCobleDVRActualGammaAFrameUnitSection K A b))).trans (h₀ b)

theorem originalCobleDVRActualGammaAFrameCoeff_actual_delta
    (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K A=a K) :
    e (originalCobleDVRActualGammaAFiniteEulerDelta K A)=(aChartT K)^2 := by
  let y := originalCobleDVRActualGammaAFrameUnitSection K A A.y
  have hy : e (q K A y)=aChartT K :=
    (originalCobleDVRActualGammaAFrameCoeff_actual_section K A e he A.y).trans A.param
  change e (q K A (y^2))=_
  exact (congrArg e (map_pow (q K A) y 2)).trans
    ((map_pow e _ _).trans (congrArg (fun z : SrcA K => z^2) hy))

end EPIPaperISexticProj.E0AlgebraicSpecialization
