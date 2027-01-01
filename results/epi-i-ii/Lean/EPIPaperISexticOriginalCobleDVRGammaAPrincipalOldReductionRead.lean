import EPIPaperISexticOriginalCobleDVRCanonicalGammaPrincipalNativeRead
import EPIPaperISexticOriginalCobleDVRCanonicalOldCommonAffineDomain

/-! The actual old-fibre section reduction is the route to the same
principal-open Γ_A coefficient. This proves regularity of the actual
canonical old radius on each physical common affine containing the
old point, by its nonzero original twenty-factor generic image. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open EPIOneMarkedRees HomogeneousLocalization
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev J₀ := OriginalCobleOldCoordinateCenter K
private abbrev ρ := MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))
private abbrev U (t : actualReesIndex (J K v)) := originalCobleDVRSelectedGluedAffineOpen K v t 1
private abbrev E (t : actualReesIndex (J K v)) :=
  originalCobleDVRSelectedSectionsEquiv K v t 1 (U K v t) rfl
private abbrev A := CommRingCat.of (SrcA K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev Y₀ := OriginalCobleGluedOldArm K
private abbrev o := originalCobleDVROldToFirst K v
private abbrev w₀ := originalCobleGammaConormalAChart K ≫ originalCobleActualStrictTransformInclusion K
private abbrev w := originalCobleGammaConormalAChart K ≫ originalCobleDVRSecondCenterInclusion K v
private abbrev D (e : SrcA K) : (Spec (A K)).Opens := PrimeSpectrum.basicOpen e
private abbrev φ (e : SrcA K) := (D K e).ι ≫ w K v
private abbrev φ₀ (e : SrcA K) := (D K e).ι ≫ w₀ K
private abbrev L := CommRingCat.of (RatFunc K)
private abbrev η := literalRatPointSource K
private abbrev P := actualAChartXZPolynomial K (originalCobleEulerAllBranchPolynomial K)

theorem originalCobleDVRGammaAPrincipalOldMorphism_comp (e : SrcA K) :
    φ₀ K e ≫ o K v = φ K v e := by
  change ((D K e).ι ≫ (originalCobleGammaConormalAChart K ≫
    originalCobleActualStrictTransformInclusion K)) ≫ o K v =
    (D K e).ι ≫ (originalCobleGammaConormalAChart K ≫
       (originalCobleActualStrictTransformInclusion K ≫ o K v))
  simp only [Category.assoc]

theorem originalCobleDVRGammaAPrincipalOldPreimage_le (e : SrcA K) (V : (Y K v).affineOpens)
    (h : (⊤ : (D K e).toScheme.Opens) ≤ (φ K v e) ⁻¹ᵁ V.val) :
    (⊤ : (D K e).toScheme.Opens) ≤
      (φ₀ K e) ⁻¹ᵁ (originalCobleDVRSecondAffineOldOpen K v V).val := by
  change (⊤ : (D K e).toScheme.Opens) ≤ (φ₀ K e) ⁻¹ᵁ ((o K v) ⁻¹ᵁ V.val)
  rw [← Scheme.Hom.comp_preimage, originalCobleDVRGammaAPrincipalOldMorphism_comp]
  exact h

theorem originalCobleDVRGammaAPrincipalRead_via_actual_old_reduction
    (e : SrcA K) (V : (Y K v).affineOpens)
    (h : (⊤ : (D K e).toScheme.Opens) ≤ (φ K v e) ⁻¹ᵁ V.val)
    (x : Γ(Y K v,V.val)) :
    (φ₀ K e).appLE (originalCobleDVRSecondAffineOldOpen K v V).val ⊤
        (originalCobleDVRGammaAPrincipalOldPreimage_le K v e V h)
        (originalCobleDVRSecondAffineReduction K v V x) =
      (φ K v e).appLE V.val ⊤ h x := by
  let q := φ₀ K e
  let r := o K v
  let W := (originalCobleDVRSecondAffineOldOpen K v V).val
  let hW := originalCobleDVRGammaAPrincipalOldPreimage_le K v e V h
  let a := q.appLE W ⊤ hW
  have h₀ : r.app V.val = r.appLE V.val W le_rfl := r.app_eq_appLE
  have h₁ := Scheme.Hom.appLE_comp_appLE q r V.val W ⊤ le_rfl hW
  have hc : r.app V.val ≫ a = (φ K v e).appLE V.val ⊤ h :=
    (congrArg (fun z => z ≫ a) h₀).trans
      (h₁.trans (Scheme.Hom.congr_appLE _ (originalCobleDVRGammaAPrincipalOldMorphism_comp K v e) _ _ _ h))
  exact ConcreteCategory.congr_hom hc x

theorem originalCobleDVRCanonicalOld_common_radius_regular
    (s : actualReesIndex (J₀ K)) (t : actualReesIndex (J K v)) (ht : (ρ K) t.val=s.val)
    (hn : originalCobleAffineNormalizationFromPlane K s.val ≠ 0)
    (hp : (J₀ K).map (originalCobleAffineNormalizationFromPlane K) =
      Ideal.span (Set.singleton (originalCobleAffineNormalizationFromPlane K s.val)))
    (V : (Y K v).affineOpens) (hV : V.val ≤ (U K v t).val) (y : Y₀ K) (hy : o K v y ∈ V.val)
    (e : SrcA K) (he : e ≠ 0)
    (h : (⊤ : (D K e).toScheme.Opens) ≤ (φ K v e) ⁻¹ᵁ V.val)
    (x : Γ(Y K v,(U K v t).val))
    (hx : originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp (E K v t x) = P K)
    (hP : P K ≠ 0) :
    IsRegular (originalCobleDVRSecondAffineReduction K v V
      ((Y K v).presheaf.map (homOfLE hV).op x)) := by
  let _ : IsDomain Γ(Y₀ K,(originalCobleDVRSecondAffineOldOpen K v V).val) :=
    originalCobleDVRCanonicalOldCommonAffine_domain K v s t ht V hV y hy
  let r := (Y K v).presheaf.map (homOfLE hV).op
  let q := originalCobleDVRSecondAffineReduction K v V
  let a := (φ K v e).appLE V.val ⊤ h
  let b := (φ₀ K e).appLE (originalCobleDVRSecondAffineOldOpen K v V).val ⊤
    (originalCobleDVRGammaAPrincipalOldPreimage_le K v e V h)
  let γ := originalCobleActualGammaA_principal_generic K e he
  let ηe := (Scheme.ΓSpecIso (L K)).hom
  have hU := h.trans ((φ K v e).preimage_mono hV)
  have hr : r ≫ a = (φ K v e).appLE (U K v t).val ⊤ hU :=
    (φ K v e).map_appLE h (homOfLE hV).op
  have hγ : ηe (γ.appTop (a (r x))) = η K (P K) :=
    (congrArg (fun z => ηe (γ.appTop z)) (ConcreteCategory.congr_hom hr x)).trans
      ((originalCobleDVRCanonicalNativeGamma_principal_generic_read K v s t ht hn hp e he hU x).trans
        (congrArg (η K) hx))
  have hRead : b (q (r x)) = a (r x) :=
    originalCobleDVRGammaAPrincipalRead_via_actual_old_reduction K v e V h (r x)
  apply IsRegular.of_ne_zero
  intro hz
  have h0 : a (r x) = 0 := hRead.symm.trans
    ((congrArg b hz).trans (map_zero b.hom))
  have hP' : η K (P K) = 0 :=
    hγ.symm.trans ((congrArg (fun z => ηe (γ.appTop z)) h0).trans
      ((congrArg ηe (map_zero γ.appTop.hom)).trans (map_zero ηe.hom)))
  exact hP ((literalRatPointSource_injective K) (hP'.trans (map_zero (η K)).symm))

end EPIPaperISexticProj.E0AlgebraicSpecialization
