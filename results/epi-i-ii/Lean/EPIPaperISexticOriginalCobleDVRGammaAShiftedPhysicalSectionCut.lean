import EPIPaperISexticOriginalCobleDVRActualGammaAFirstPlaneMap

/-! Polynomial sections on the actual moving first chart, read after the
genuine Γ_A open restriction. In particular this directly applies to F
and to the original directional polynomial of the same moving mark. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center separator)
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open EPIOneMarkedRees HomogeneousLocalization
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] recoveredCobleDVRNativeSelectedChart_openImmersion
universe u

private theorem actual_Spec_appTop_on_base_inverse {A B : CommRingCat.{u}}
    (f : A ⟶ B) (p : A) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso A).inv p) = (Scheme.ΓSpecIso B).inv (f p) := by
  let a := Scheme.ΓSpecIso A
  let b := Scheme.ΓSpecIso B
  apply (ConcreteCategory.bijective_of_isIso b.hom).injective
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality f) (a.inv p)).trans
    ((congrArg f (ConcreteCategory.congr_hom a.inv_hom_id p)).trans
      (ConcreteCategory.congr_hom b.inv_hom_id (f p)).symm)

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev A := CommRingCat.of (SrcA K)
private abbrev R := CommRingCat.of (Plane K)
private abbrev A₀ := CommRingCat.of (Poly₂ K)
private abbrev F := CommRingCat.ofHom (originalCobleAffineNormalizationFromPlane K)
private abbrev ρ := CommRingCat.ofHom (MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K)))
private abbrev G :=
  (originalCobleGammaConormalAChart K ≫ originalCobleActualStrictTransformInclusion K) ≫
    originalCobleDVROldToFirst K v
private abbrev U := originalCobleDVRShiftedRadialOpen K v
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev t := originalCobleDVRShiftedRadialIndex K v
private abbrev s (i : Fin 10) := separator (originalCobleDVRMarkedArc K v) i
private abbrev d (i : Fin 10) (c : K) :=
  originalCobleDVRSelectedReesDenominator K v (t K v i c) (s K v i)
private abbrev hd (i : Fin 10) (c : K) :=
  originalCobleDVRSelectedReesDenominator_degree K v (t K v i c) (s K v i)
private abbrev B (i : Fin 10) (c : K) := CommRingCat.of (Away (reesAlgebra.grade (J K v)) (d K v i c))
private abbrev β (i : Fin 10) (c : K) : R K ⟶ B K v i c :=
  CommRingCat.ofHom (originalCobleDVRReesAwayCoeff K v (d K v i c))
private abbrev j (i : Fin 10) (c : K) := recoveredCobleDVRNativeSelectedChart K v (d K v i c) (hd K v i c)
private abbrev E (i : Fin 10) (c : K) := originalCobleDVRSelectedSectionsEquiv K v
  (t K v i c) (s K v i) (U K v i c) rfl

omit [CharZero K] [IsAlgClosed K] in
private theorem coeff_poly_constant_specializes (f : Poly₂ K) :
    ρ K ((MvPolynomial.map (σ := Fin 2) (PowerSeries.C : K →+* PowerSeries K)) f) = f := by
  let k := MvPolynomial.map (σ := Fin 2) (PowerSeries.C : K →+* PowerSeries K)
  let q := MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))
  have hq : q.comp k = RingHom.id (Poly₂ K) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change q (k (MvPolynomial.C a)) = MvPolynomial.C a
      simp only [k,q,MvPolynomial.map_C,PowerSeries.constantCoeff_C]
    · intro a
      change q (k (MvPolynomial.X a)) = MvPolynomial.X a
      simp only [k,q,MvPolynomial.map_X]
  exact RingHom.congr_fun hq f

theorem originalCobleDVRGammaA_shifted_section_cut_read
    (i : Fin 10) (c : K) (V : (Spec (A K)).Opens)
    (hV : V ≤ G K v ⁻¹ᵁ (U K v i c).val) :
    ∃ ℓ : V.toScheme ⟶ Spec (B K v i c), ℓ ≫ j K v i c = V.ι ≫ G K v ∧
      ∀ p : Poly₂ K,
        ℓ.appTop ((Scheme.ΓSpecIso (B K v i c)).inv
          (E K v i c (originalCobleDVRShiftedRadialSectionEval K v i c p))) =
        V.ι.appTop ((Scheme.ΓSpecIso (A K)).inv (F K p)) := by
  let j₀ := j K v i c
  let U₀ := U K v i c
  let β₀ := β K v i c
  let k := ρ K ≫ F K
  have hIm : U₀.val = j₀.opensRange :=
    ((recoveredCobleDVRNativeSelectedChart_top_image K v (d K v i c) (hd K v i c)).symm).trans
      (j₀.image_top_eq_opensRange)
  have hIn : Set.range (V.ι ≫ G K v) ⊆ Set.range j₀ := by
    rintro _ ⟨x,rfl⟩
    have hx : (V.ι ≫ G K v) x ∈ U₀.val := hV x.property
    exact Scheme.Hom.mem_opensRange.mp ((congrArg (fun W => (V.ι ≫ G K v) x ∈ W) hIm).mp hx)
  let ℓ := IsOpenImmersion.lift j₀ (V.ι ≫ G K v) hIn
  have hℓ : ℓ ≫ j₀ = V.ι ≫ G K v := IsOpenImmersion.lift_fac _ _ _
  have hπ : ℓ ≫ Spec.map β₀ = V.ι ≫ Spec.map k :=
    originalCobleDVRActualGammaA_physical_shifted_chart_plane_read K v i c V ℓ hℓ
  refine ⟨ℓ,hℓ,fun p => ?_⟩
  let q : R K := (MvPolynomial.map (σ := Fin 2) (PowerSeries.C : K →+* PowerSeries K)) p
  let rq := (Scheme.ΓSpecIso (R K)).inv q
  let a := Scheme.ΓSpecIso (B K v i c)
  let b := Scheme.ΓSpecIso (A K)
  have hE : E K v i c (originalCobleDVRShiftedRadialSectionEval K v i c p) = β₀ q :=
    originalCobleDVRShiftedRadialSectionEval_is_native_pullback K v i c p
  have hApp : (Spec.map β₀).appTop ≫ ℓ.appTop = (Spec.map k).appTop ≫ V.ι.appTop :=
    (Scheme.Hom.comp_appTop ℓ (Spec.map β₀)).symm.trans
      ((congrArg Scheme.Hom.appTop hπ).trans (Scheme.Hom.comp_appTop V.ι (Spec.map k)))
  have hCoeff : k q = F K p :=
    congrArg (F K) (coeff_poly_constant_specializes K p)
  calc
    _ = ℓ.appTop (a.inv (β₀ q)) := congrArg (fun z => ℓ.appTop (a.inv z)) hE
    _ = ℓ.appTop ((Spec.map β₀).appTop rq) :=
      congrArg ℓ.appTop (actual_Spec_appTop_on_base_inverse β₀ q).symm
    _ = V.ι.appTop ((Spec.map k).appTop rq) := ConcreteCategory.congr_hom hApp rq
    _ = V.ι.appTop (b.inv (k q)) := congrArg V.ι.appTop (actual_Spec_appTop_on_base_inverse k q)
    _ = _ := congrArg (fun z => V.ι.appTop (b.inv z)) hCoeff

end EPIPaperISexticProj.E0AlgebraicSpecialization
