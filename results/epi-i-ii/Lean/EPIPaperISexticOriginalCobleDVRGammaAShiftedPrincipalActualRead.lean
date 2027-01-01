import EPIPaperISexticOriginalCobleDVRGammaAShiftedPhysicalSectionCut
import EPIPaperISexticOriginalCobleDVRCanonicalGammaPrincipalNativeRead

/-! Actual local section readback of the moving marked directional
polynomial on Γ_A, via the exact true first-family chart projection.
This supplies its own generic readback on a true principal refinement. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center separator Plane)
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open EPIOneMarkedRees HomogeneousLocalization
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev A := CommRingCat.of (SrcA K)
private abbrev L := CommRingCat.of (RatFunc K)
private abbrev X := Spec (A K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev g := originalCobleGammaConormalAChart K
private abbrev θ := (g K ≫ originalCobleActualStrictTransformInclusion K) ≫ originalCobleDVROldToFirst K v
private abbrev w := g K ≫ originalCobleDVRSecondCenterInclusion K v
private abbrev D (e : SrcA K) : (X K).Opens := PrimeSpectrum.basicOpen e
private abbrev U (i : Fin 10) (c : K) := originalCobleDVRShiftedRadialOpen K v i c
private abbrev t (i : Fin 10) (c : K) := originalCobleDVRShiftedRadialIndex K v i c
private abbrev s (i : Fin 10) := separator (originalCobleDVRMarkedArc K v) i
private abbrev d (i : Fin 10) (c : K) := originalCobleDVRSelectedReesDenominator K v (t K v i c) (s K v i)
private abbrev hd (i : Fin 10) (c : K) := originalCobleDVRSelectedReesDenominator_degree K v (t K v i c) (s K v i)
private abbrev B (i : Fin 10) (c : K) := CommRingCat.of (Away (reesAlgebra.grade (J K v)) (d K v i c))
private abbrev j (i : Fin 10) (c : K) := recoveredCobleDVRNativeSelectedChart K v (d K v i c) (hd K v i c)
private abbrev E (i : Fin 10) (c : K) := originalCobleDVRSelectedSectionsEquiv K v
  (t K v i c) (s K v i) (U K v i c) rfl
private abbrev f := originalCobleAffineNormalizationFromPlane K

theorem originalCobleDVRGammaAShiftedPrincipal_actual_section_read
    (i : Fin 10) (c : K) (d₀ : SrcA K)
    (hD : D K d₀ ≤ θ K v ⁻¹ᵁ (U K v i c).val)
    (h : (⊤ : (D K d₀).toScheme.Opens) ≤ ((D K d₀).ι ≫ w K v) ⁻¹ᵁ (U K v i c).val)
    (p : Poly₂ K) :
    ((D K d₀).ι ≫ w K v).appLE (U K v i c).val ⊤ h
      (originalCobleDVRShiftedRadialSectionEval K v i c p) =
      (D K d₀).ι.appTop ((Scheme.ΓSpecIso (A K)).inv (f K p)) := by
  let j₀ := j K v i c
  let U₀ := U K v i c
  let S := D K d₀
  let E₀ := E K v i c
  let e := Scheme.ΓSpecIso (B K v i c)
  let z := originalCobleDVRShiftedRadialSectionEval K v i c p
  obtain ⟨a,ha,hRead⟩ := originalCobleDVRGammaA_shifted_section_cut_read K v i c S hD
  have hw : θ K v = w K v := Category.assoc _ _ _
  have hc : a ≫ j₀ = S.ι ≫ w K v := ha.trans (congrArg (fun x => S.ι ≫ x) hw)
  have hj : (⊤ : (Spec (B K v i c)).Opens) ≤ j₀ ⁻¹ᵁ U₀.val :=
    recoveredCobleDVRNativeSelectedChart_top_le K v (d K v i c) (hd K v i c) U₀ rfl
  have haa : (⊤ : S.toScheme.Opens) ≤ a ⁻¹ᵁ (⊤ : (Spec (B K v i c)).Opens) :=
    a.preimage_top.symm.le
  let q := j₀.appLE U₀.val ⊤ hj
  have hMap : q ≫ a.appTop = (S.ι ≫ w K v).appLE U₀.val ⊤ h :=
    (congrArg (fun x => q ≫ x) a.app_eq_appLE).trans
      ((Scheme.Hom.appLE_comp_appLE a j₀ U₀.val ⊤ ⊤ hj haa).trans
        (Scheme.Hom.congr_appLE _ hc _ _ _ h))
  have hE : E₀ z = e.hom (q z) :=
    recoveredCobleDVRNativeSelectedSections_apply K v (d K v i c) (hd K v i c) U₀ rfl z
  have hZ : q z = e.inv (E₀ z) :=
    (e.hom_inv_id_apply (q z)).symm.trans (congrArg e.inv hE.symm)
  exact (ConcreteCategory.congr_hom hMap z).symm.trans
    ((congrArg a.appTop hZ).trans (hRead p))

theorem originalCobleDVRGammaAShiftedPrincipal_actual_generic_read
    (i : Fin 10) (c : K) (d₀ : SrcA K) (h₀ : d₀ ≠ 0)
    (hD : D K d₀ ≤ θ K v ⁻¹ᵁ (U K v i c).val)
    (h : (⊤ : (D K d₀).toScheme.Opens) ≤ ((D K d₀).ι ≫ w K v) ⁻¹ᵁ (U K v i c).val)
    (p : Poly₂ K) :
    (Scheme.ΓSpecIso (L K)).hom ((originalCobleActualGammaA_principal_generic K d₀ h₀).appTop
      (((D K d₀).ι ≫ w K v).appLE (U K v i c).val ⊤ h
        (originalCobleDVRShiftedRadialSectionEval K v i c p))) =
        literalRatPointSource K (f K p) := by
  let e := Scheme.ΓSpecIso (A K)
  let q := originalCobleActualGammaA_principal_generic K d₀ h₀
  let z := e.inv (f K p)
  have hr := originalCobleDVRGammaAShiftedPrincipal_actual_section_read K v i c d₀ hD h p
  exact (congrArg (fun x => (Scheme.ΓSpecIso (L K)).hom (q.appTop x)) hr).trans
    ((originalCobleActualGammaA_principal_generic_from_global_value K d₀ h₀ z).trans
      (congrArg (literalRatPointSource K) (e.inv_hom_id_apply (f K p))))

end EPIPaperISexticProj.E0AlgebraicSpecialization
