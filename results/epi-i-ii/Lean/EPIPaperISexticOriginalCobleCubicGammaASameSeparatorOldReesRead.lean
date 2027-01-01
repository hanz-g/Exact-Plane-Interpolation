import EPIPaperISexticOriginalCobleOriginalGammaAOldChartPlaneReadback

/-! The original normalized Γ_A on the true old Rees overlap and
separator lifts into the same original native Rees chart. The ring map
retains every original plane coefficient. No abstract localization
point or second family is substituted. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII TopologicalSpace
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] actual_old_Rees_glued_chart_isOpenImmersion
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev J := OriginalCobleOldCoordinateCenter K
private abbrev F := originalCobleAffineNormalizationFromPlane K

theorem original_Coble_GammaA_old_same_separator_coefficient_map
    (s t : actualReesIndex (J K)) (σ : Poly₂ K) (hn : F K s.val ≠ 0)
    (hp : (J K).map (F K) = Ideal.span (Set.singleton (F K s.val))) :
    let r := originalCobleActualGammaA_oldReesRatio K s t hn hp
    let A := Localization.Away (r * F K σ)
    let B := actualReesChart (J K) t
    let j : SrcA K →+* A := algebraMap (SrcA K) A
    ∃ φ : B →+* A,
      φ.comp (algebraMap (Poly₂ K) B) = j.comp (F K) ∧
      Spec.map (CommRingCat.ofHom φ) ≫ originalCobleOldReesAffineToGlued K t =
        Spec.map (CommRingCat.ofHom j) ≫
          (originalCobleGammaConormalAChart K ≫ originalCobleActualStrictTransformInclusion K) := by
  let r := originalCobleActualGammaA_oldReesRatio K s t hn hp
  let A := Localization.Away (r * F K σ)
  let B := actualReesChart (J K) t
  let j : SrcA K →+* A := algebraMap (SrcA K) A
  let ι := originalCobleGammaConormalAChart K ≫ originalCobleActualStrictTransformInclusion K
  let k := originalCobleOldReesAffineToGlued K t
  let V : (Spec (CommRingCat.of (SrcA K))).Opens := ι ⁻¹ᵁ k.opensRange
  let θ := Spec.map (CommRingCat.ofHom j)
  have hV : V = PrimeSpectrum.basicOpen r :=
    originalCobleActualGammaA_oldReesOpen_preimage K s t hn hp
  have huv : IsUnit (j r) := by
    have h : IsUnit (j (r * F K σ)) :=
      IsLocalization.map_units A (⟨r * F K σ,⟨1,pow_one _⟩⟩ : Submonoid.powers (r * F K σ))
    exact (IsUnit.mul_iff.mp ((congrArg IsUnit (map_mul j r (F K σ))).mp h)).1
  have hs : Set.range θ ⊆ Set.range V.ι := by
    rintro _ ⟨x,rfl⟩
    have hf : θ ⁻¹ᵁ V = (PrimeSpectrum.basicOpen (j r) : (Spec (CommRingCat.of A)).Opens) :=
      (congrArg (fun W => θ ⁻¹ᵁ W) hV).trans (SpecMap_preimage_basicOpen (CommRingCat.ofHom j) r)
    have hx : x ∈ θ ⁻¹ᵁ V := by
      rw [hf]
      exact (PrimeSpectrum.mem_basicOpen (j r) (show PrimeSpectrum A from x)).mpr
        ((show PrimeSpectrum A from x).asIdeal.notMem_of_isUnit huv)
    exact ⟨⟨θ x,(Scheme.Hom.mem_preimage θ).mp hx⟩,rfl⟩
  let e := IsOpenImmersion.lift V.ι θ hs
  have he : e ≫ V.ι = θ := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨χ,hχ,hB⟩ := originalCobleActualGammaA_oldChartPlane_readback K s t hn hp
  let d := e ≫ χ
  let φ : B →+* A := (Spec.preimage d).hom
  have hφ : Spec.map (CommRingCat.ofHom φ) = d := Spec.map_preimage d
  let u := CommRingCat.ofHom (algebraMap (Poly₂ K) B)
  let v := CommRingCat.ofHom (F K)
  have hD : d ≫ Spec.map u = θ ≫ Spec.map v :=
    (Category.assoc e χ _).trans ((congrArg (fun z => e ≫ z) hB).trans
      ((Category.assoc e V.ι _).symm.trans (congrArg (fun z => z ≫ Spec.map v) he)))
  have hComm : u ≫ Spec.preimage d = v ≫ CommRingCat.ofHom j := by
    have h := congrArg Spec.preimage hD
    rw [Spec.preimage_comp,Spec.preimage_comp,Spec.preimage_map,Spec.preimage_map,Spec.preimage_map] at h
    exact h
  refine ⟨φ,congrArg CommRingCat.Hom.hom hComm,?_⟩
  exact (congrArg (fun z => z ≫ k) hφ).trans
    ((Category.assoc e χ k).trans ((congrArg (fun z => e ≫ z) hχ).trans
      ((Category.assoc e V.ι ι).symm.trans (congrArg (fun z => z ≫ ι) he))))

end EPIPaperISexticProj.E0AlgebraicSpecialization
