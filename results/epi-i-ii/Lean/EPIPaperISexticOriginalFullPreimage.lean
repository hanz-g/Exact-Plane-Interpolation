import EPIPaperISexticOriginalGlobalChartGlue

/-! The full inverse images of all three standard opens under the actual
already glued sextic morphism. In the source chart the localization
element is the sixth power of a ratio. In the target chart it is the
ratio itself. Basic opens, not these elements, are compared. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory HomogeneousLocalization TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

theorem literalSexticOriginalSourceLocalizationElem (i j : Fin 3) :
    (Away.isLocalizationElem (forms_grade K i) (forms_grade K j) : FormChart K i) =
      (formRatio K i j) ^ 6 := by
  apply HomogeneousLocalization.val_injective
  let f : Poly K := forms K i
  let g : Poly K := forms K j
  let s : Submonoid.powers f := ⟨f, ⟨1, pow_one f⟩⟩
  let s₆ : Submonoid.powers f := ⟨f ^ 6, ⟨6, rfl⟩⟩
  have hs : s₆ = s ^ 6 := by
    apply Subtype.ext
    exact (SubmonoidClass.coe_pow s 6).symm
  have h := congrArg (fun t : Submonoid.powers f => Localization.mk (g ^ 6) t) hs
  simpa only [Away.isLocalizationElem, formRatio, HomogeneousLocalization.val_pow,
    Away.val_mk, Localization.mk_pow, pow_one, f, g, s, s₆] using h

theorem literalSexticOriginalPlaneLocalizationElem (i j : Fin 3) :
    (Away.isLocalizationElem (planeY_grade K i) (planeY_grade K j) : PlaneChart K i) =
      literalTargetRatio K i j := by
  simp only [Away.isLocalizationElem, literalTargetRatio, pow_one]

theorem literalSexticOriginalSourceChart_preimage (i j : Fin 3) :
    (literalSourceChartInclusion K i) ⁻¹ᵁ (Proj.basicOpen (grade K) (forms K j)) =
      (PrimeSpectrum.basicOpen (formRatio K i j) : (Spec (CommRingCat.of (FormChart K i))).Opens) := by
  have h := Proj.awayι_preimage_basicOpen (grade K) (forms_grade K i) (by decide : 0 < (6 : ℕ))
    (forms_grade K j) (by decide : 0 < (6 : ℕ))
  rw [literalSexticOriginalSourceLocalizationElem K i j,
    PrimeSpectrum.basicOpen_pow _ _ (by decide : 0 < (6 : ℕ))] at h
  exact h

theorem literalSexticOriginalPlaneChart_preimage (i j : Fin 3) :
    (literalSexticOriginalPlaneInclusion K i) ⁻¹ᵁ (Proj.basicOpen (planeGrade K) (planeY K j)) =
      (PrimeSpectrum.basicOpen (literalTargetRatio K i j) :
        (Spec (CommRingCat.of (PlaneChart K i))).Opens) := by
  have h := Proj.awayι_preimage_basicOpen (planeGrade K) (planeY_grade K i) Nat.zero_lt_one
    (planeY_grade K j) Nat.zero_lt_one
  rw [literalSexticOriginalPlaneLocalizationElem K i j] at h
  exact h

theorem literalSexticOriginalToPlane_preimage_on_sourceChart (i j : Fin 3) :
    (literalSourceChartInclusion K i) ⁻¹ᵁ
        ((literalSexticOriginalToPlane K) ⁻¹ᵁ (Proj.basicOpen (planeGrade K) (planeY K j))) =
      (literalSourceChartInclusion K i) ⁻¹ᵁ (Proj.basicOpen (grade K) (forms K j)) := by
  let X : Scheme.{u} := Spec (CommRingCat.of (FormChart K i))
  let T : Scheme.{u} := Spec (CommRingCat.of (PlaneChart K i))
  let s : X ⟶ Proj (grade K) := literalSourceChartInclusion K i
  let p : T ⟶ Proj (planeGrade K) := literalSexticOriginalPlaneInclusion K i
  let f : Proj (grade K) ⟶ Proj (planeGrade K) := literalSexticOriginalToPlane K
  let g : X ⟶ T := Spec.map (CommRingCat.ofHom (literalPullback K i))
  let U : (Proj (planeGrade K)).Opens := Proj.basicOpen (planeGrade K) (planeY K j)
  let V : (Proj (grade K)).Opens := Proj.basicOpen (grade K) (forms K j)
  have h₀ : s ⁻¹ᵁ (f ⁻¹ᵁ U) = (s ≫ f) ⁻¹ᵁ U := (Scheme.Hom.comp_preimage s f U).symm
  have hc : s ≫ f = g ≫ p := literalSexticOriginalToPlane_chart K i
  have h₁ : (s ≫ f) ⁻¹ᵁ U = (g ≫ p) ⁻¹ᵁ U :=
    congrArg (fun a : X ⟶ Proj (planeGrade K) => a ⁻¹ᵁ U) hc
  have h₂ : (g ≫ p) ⁻¹ᵁ U = g ⁻¹ᵁ (p ⁻¹ᵁ U) := Scheme.Hom.comp_preimage g p U
  have h₃ : p ⁻¹ᵁ U = (PrimeSpectrum.basicOpen (literalTargetRatio K i j) : T.Opens) :=
    literalSexticOriginalPlaneChart_preimage K i j
  have h₄ : (g ⁻¹ᵁ (PrimeSpectrum.basicOpen (literalTargetRatio K i j) : T.Opens)) =
      (PrimeSpectrum.basicOpen (literalPullback K i (literalTargetRatio K i j)) : X.Opens) :=
    SpecMap_preimage_basicOpen (CommRingCat.ofHom (literalPullback K i)) (literalTargetRatio K i j)
  have h₅ : (PrimeSpectrum.basicOpen (literalPullback K i (literalTargetRatio K i j)) : X.Opens) =
      (PrimeSpectrum.basicOpen (formRatio K i j) : X.Opens) :=
    congrArg (fun r : FormChart K i => (PrimeSpectrum.basicOpen r : X.Opens))
      (literalPullback_ratio_exact K i j)
  have h₆ : s ⁻¹ᵁ V = (PrimeSpectrum.basicOpen (formRatio K i j) : X.Opens) :=
    literalSexticOriginalSourceChart_preimage K i j
  exact h₀.trans (h₁.trans (h₂.trans ((congrArg (fun W : T.Opens => g ⁻¹ᵁ W) h₃).trans
    (h₄.trans (h₅.trans h₆.symm)))))

theorem literalSexticOriginalToPlane_full_preimage (j : Fin 3) :
    (literalSexticOriginalToPlane K) ⁻¹ᵁ (Proj.basicOpen (planeGrade K) (planeY K j)) =
      Proj.basicOpen (grade K) (forms K j) := by
  ext p
  let U : (Proj (planeGrade K)).Opens := Proj.basicOpen (planeGrade K) (planeY K j)
  let V : (Proj (grade K)).Opens := Proj.basicOpen (grade K) (forms K j)
  obtain ⟨i, z, rfl⟩ := (sexticAffineCover K).openCover.exists_eq p
  have hz : z ∈ (literalSourceChartInclusion K i) ⁻¹ᵁ ((literalSexticOriginalToPlane K) ⁻¹ᵁ U) ↔
      z ∈ (literalSourceChartInclusion K i) ⁻¹ᵁ V :=
    Iff.of_eq (congrArg (fun W : (Spec (CommRingCat.of (FormChart K i))).Opens => z ∈ W)
      (literalSexticOriginalToPlane_preimage_on_sourceChart K i j))
  have hp : ((sexticAffineCover K).openCover.f i) z =
      (literalSourceChartInclusion K i) z := rfl
  change ((sexticAffineCover K).openCover.f i) z ∈ ((literalSexticOriginalToPlane K) ⁻¹ᵁ U) ↔
    ((sexticAffineCover K).openCover.f i) z ∈ V
  rw [hp]
  exact ((literalSourceChartInclusion K i).mem_preimage (x := z)
    (U := (literalSexticOriginalToPlane K) ⁻¹ᵁ U)).symm.trans
      (hz.trans ((literalSourceChartInclusion K i).mem_preimage (x := z) (U := V)))

end EPIPaperISexticProj
