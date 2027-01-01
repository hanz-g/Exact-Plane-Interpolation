import EPIPaperISexticOriginalCobleDVRGammaAPrincipalOldReductionRead
import EPIPaperISexticOriginalCobleDVRGammaAShiftedPrincipalActualRead
import EPIPaperISexticOriginalCobleDVRCanonicalAndShiftedActualOldRemainder
import EPIPaperISexticOriginalCobleActualGammaATranslatedFiniteCorrectionAssembly

/-! The translated target R_shift on the SAME actual common physical
first-family affine; uses unchanged native radius/old reduction and
new germ regularity rather than an invented coefficient value. -/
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
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev Y₀ := OriginalCobleGluedOldArm K
private abbrev o := originalCobleDVROldToFirst K v
private abbrev w₀ := originalCobleGammaConormalAChart K ≫ originalCobleActualStrictTransformInclusion K
private abbrev θ := w₀ K ≫ o K v
private abbrev w := originalCobleGammaConormalAChart K ≫ originalCobleDVRSecondCenterInclusion K v
private abbrev A := CommRingCat.of (SrcA K)
private abbrev L := CommRingCat.of (RatFunc K)
private abbrev D (e : SrcA K) : (Spec (A K)).Opens := PrimeSpectrum.basicOpen e
private abbrev η := literalRatPointSource K
private abbrev P := originalCobleCoframePolyFiniteA K
private abbrev coframeScalar := (originalCobleCoframeFormFiniteA K)^6
private abbrev U (t : actualReesIndex (J K v)) := originalCobleDVRSelectedGluedAffineOpen K v t 1
private abbrev S (i : Fin 10) (c : K) := originalCobleDVRShiftedRadialOpen K v i c
private abbrev d (t : actualReesIndex (J K v)) := originalCobleDVRSelectedReesDenominator K v t 1
private abbrev B (t : actualReesIndex (J K v)) := Away (reesAlgebra.grade (J K v)) (d K v t)
private abbrev E (t : actualReesIndex (J K v)) :=
  originalCobleDVRSelectedSectionsEquiv K v t 1 (U K v t) rfl
private abbrev β (t : actualReesIndex (J K v)) := originalCobleDVRReesAwayCoeff K v (d K v t)
private abbrev F (t : actualReesIndex (J K v)) :=
  β K v t ((MvPolynomial.map (σ := Fin 2) (PowerSeries.C : K →+* PowerSeries K))
    (literalOriginalY0Equation K))
private abbrev u (t : actualReesIndex (J K v)) := β K v t t.val
private abbrev τ (t : actualReesIndex (J K v)) := β K v t (MvPolynomial.C (PowerSeries.X : PowerSeries K))
private abbrev G (i : Fin 10) := originalCobleEulerDVRDirectionalPolynomial K v i
private abbrev r {U V : (Y K v).Opens} (h : U ≤ V) : Γ(Y K v,V) ⟶ Γ(Y K v,U) :=
  (Y K v).presheaf.map (homOfLE h).op
private abbrev Q (V : (Y K v).affineOpens) := originalCobleDVRSecondAffineOldOpen K v V
private abbrev R (V : (Y K v).affineOpens) := originalCobleDVRSecondAffineReduction K v V
private abbrev read (e : SrcA K) (he : e ≠ 0) : Γ((D K e).toScheme,⊤) →+* RatFunc K :=
  (Scheme.ΓSpecIso (L K)).hom.hom.comp (originalCobleActualGammaA_principal_generic K e he).appTop.hom

theorem originalCobleDVRActualGammaA_native_local_translated_branch_correction
    (shift : K)
    (s : actualReesIndex (J₀ K)) (t : actualReesIndex (J K v)) (ht : (ρ K) t.val = s.val)
    (hn : originalCobleAffineNormalizationFromPlane K s.val ≠ 0)
    (hp : (J₀ K).map (originalCobleAffineNormalizationFromPlane K) =
      Ideal.span (Set.singleton (originalCobleAffineNormalizationFromPlane K s.val)))
    (g H : B K v t) (hF : F K v t-(u K v t)^2*g = τ K v t*H)
    (hU : originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp (u K v t) = P K)
    (hP : P K ≠ 0) (i : Fin 10) (c : K)
    (V : (Y K v).affineOpens) (h₀ : V.val ≤ (U K v t).val) (h₁ : V.val ≤ (S K v i c).val)
    (e : SrcA K) (he : e ≠ 0) (p : PrimeSpectrum (SrcA K)) (hpE : p ∈ D K e)
    (hD : D K e ≤ (θ K v) ⁻¹ᵁ V.val)
    (z : Γ((D K e).toScheme,⊤))
    (hz : read K e he z = originalCobleDVRActualNormalizedDirectionalRational K v i -
      originalCobleActualTranslatedEulerThreePoleRational K shift) :
    ∃ b : Γ((D K e).toScheme,⊤),
      read K e he b = originalCobleActualGammaA_translated_finite_correction_value K shift
        (coframeScalar K * originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp H) := by
  let X := D K e
  let f := X.ι ≫ w K v
  let ψ := originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp
  let E₀ := E K v t
  let R₀ := R K v V
  let Q₀ := (Q K v V).val
  let Z := X.ι ≫ w₀ K
  let η₀ := read K e he
  have hw : θ K v = w K v := Category.assoc _ _ _
  have hW : D K e ≤ (w K v) ⁻¹ᵁ V.val :=
    hD.trans (congrArg (fun a : Spec (A K) ⟶ Y K v => a ⁻¹ᵁ V.val) hw).le
  have hf : (⊤ : X.toScheme.Opens) ≤ f ⁻¹ᵁ V.val :=
    X.ι_preimage_self.ge.trans (X.ι.preimage_mono hW)
  have hX : (o K v) (w₀ K p) ∈ V.val := by
    have h := (Scheme.Hom.mem_preimage (θ K v)).mp (hD hpE)
    exact (congrArg (fun y : Y K v => y ∈ V.val)
      (Scheme.Hom.comp_apply (w₀ K) (o K v) p)).mp h
  have hreg := originalCobleDVRCanonicalOld_common_radius_regular K v s t ht hn hp V h₀
    (w₀ K p) hX e he hf (originalCobleDVRCanonicalSelectedRadius K v t)
    ((congrArg ψ (E₀.apply_symm_apply (u K v t))).trans hU) hP
  obtain ⟨c₀,hc₀⟩ := originalCobleDVRCanonicalAndShifted_actual_old_remainder K v t i c
    V h₀ h₁ g H hF hreg
  let a := f.appLE V.val ⊤ hf
  let b := Z.appLE Q₀ ⊤ (originalCobleDVRGammaAPrincipalOldPreimage_le K v e V hf)
  let α := η₀.comp b.hom
  have hOld (x : Γ(Y K v,V.val)) : α (R₀ x) = η₀ (a x) :=
    congrArg η₀ (originalCobleDVRGammaAPrincipalRead_via_actual_old_reduction K v e V hf x)
  have hCanon (x : B K v t) : α (R₀ (r K v h₀ (E₀.symm x))) = η K (ψ x) := by
    have hf₀ := hf.trans (f.preimage_mono h₀)
    have hm : r K v h₀ ≫ a = f.appLE (U K v t).val ⊤ hf₀ :=
      f.map_appLE hf (homOfLE h₀).op
    exact (hOld _).trans ((congrArg η₀ (ConcreteCategory.congr_hom hm (E₀.symm x))).trans
      ((originalCobleDVRCanonicalNativeGamma_principal_generic_read K v s t ht hn hp e he hf₀
        (E₀.symm x)).trans (congrArg (fun z => η K (ψ z)) (E₀.apply_symm_apply x))))
  let GS := originalCobleDVRShiftedRadialSectionEval K v i c (G K v i)
  have hShift : α (R₀ (r K v h₁ GS)) =
      η K (originalCobleAffineNormalizationFromPlane K (G K v i)) := by
    have hf₁ := hf.trans (f.preimage_mono h₁)
    have hm : r K v h₁ ≫ a = f.appLE (S K v i c).val ⊤ hf₁ :=
      f.map_appLE hf (homOfLE h₁).op
    exact (hOld _).trans ((congrArg η₀ (ConcreteCategory.congr_hom hm GS)).trans
      (originalCobleDVRGammaAShiftedPrincipal_actual_generic_read K v i c e he
        (hD.trans ((θ K v).preimage_mono h₁)) hf₁ (G K v i)))
  have hRad : α (R₀ (r K v h₀ (originalCobleDVRCanonicalSelectedRadius K v t))) = η K (P K) :=
    (hCanon (u K v t)).trans (congrArg (η K) hU)
  have hDiff : η K (ψ H)-η K (originalCobleAffineNormalizationFromPlane K (G K v i)) =
      (η K (P K))^2*α c₀ := by
    let p₀ := R₀ (r K v h₀ (E₀.symm H))
    let p₁ := R₀ (r K v h₁ GS)
    let pR := R₀ (r K v h₀ (originalCobleDVRCanonicalSelectedRadius K v t))
    calc
      _ = α p₀-α p₁ := (congrArg₂ (fun x y : RatFunc K => x-y) (hCanon H) hShift).symm
      _ = α (p₀-p₁) := (map_sub α p₀ p₁).symm
      _ = α (pR^2*c₀) := congrArg α hc₀
      _ = _ := (map_mul α _ _).trans
        (congrArg (fun x : RatFunc K => x*α c₀)
          ((map_pow α pR 2).trans (congrArg (fun x : RatFunc K => x^2) hRad)))
  let zA := X.ι.appTop ((Scheme.ΓSpecIso (A K)).inv (coframeScalar K))
  have hZA : η₀ zA = η K (coframeScalar K) :=
    (originalCobleActualGammaA_principal_generic_from_global_value K e he
      ((Scheme.ΓSpecIso (A K)).inv (coframeScalar K))).trans
      (congrArg (η K) ((Scheme.ΓSpecIso (A K)).inv_hom_id_apply (coframeScalar K)))
  refine ⟨zA*(b c₀)+z,?_⟩
  calc
    _ = η₀ zA*α c₀+η₀ z :=
      (map_add η₀ _ _).trans (congrArg (fun x : RatFunc K => x+η₀ z) (map_mul η₀ _ _))
    _ = η K (coframeScalar K)*α c₀ + (originalCobleDVRActualNormalizedDirectionalRational K v i
        - originalCobleActualTranslatedEulerThreePoleRational K shift) :=
      congrArg₂ (fun x y : RatFunc K => x*α c₀+y) hZA hz
    _ = _ := originalCobleDVRActualGammaA_translated_coframe_correction_add_remainder K v i shift (ψ H) (α c₀) hP hDiff

end EPIPaperISexticProj.E0AlgebraicSpecialization
