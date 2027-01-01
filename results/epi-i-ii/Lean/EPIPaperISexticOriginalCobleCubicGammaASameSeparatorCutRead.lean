import EPIPaperISexticOriginalCobleCubicGammaASameSeparatorOldReesRead
import EPIPaperISexticOriginalCobleCubicGammaASameRadiusLocalization
import EPIPaperISexticOriginalCobleOldActualSeparatorLeftArrow

/-! The normalized Γ_A localization factors through the real selected
separator chart, preserves its genuine plane coefficient map and reads
the same radius as a unit multiple of the actual conductor. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII EPI.CobleReesSeparatorCut
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev J := OriginalCobleOldCoordinateCenter K
private abbrev F := originalCobleAffineNormalizationFromPlane K

theorem original_Coble_GammaA_same_selected_cut_coefficient_and_radius
    (s t : actualReesIndex (J K)) (σ : Poly₂ K) (hn : F K s.val ≠ 0)
    (hp : (J K).map (F K) = Ideal.span (Set.singleton (F K s.val))) :
    let r := originalCobleActualGammaA_oldReesRatio K s t hn hp
    let A := Localization.Away (r * F K σ)
    let C := Cut (J K) t σ
    let j : SrcA K →+* A := algebraMap (SrcA K) A
    ∃ φ : C →+* A,
      φ.comp (coefficient (J K) t σ) = j.comp (F K) ∧
      (∃ ρ : Aˣ, φ (coefficient (J K) t σ t.val) = (ρ : A) * j (F K s.val)) ∧
      Spec.map (CommRingCat.ofHom φ) ≫
          (originalCobleOldActualSeparatorLeftArrow K t σ ≫ originalCobleOldLeftEmbedding K) =
        Spec.map (CommRingCat.ofHom j) ≫
          (originalCobleGammaConormalAChart K ≫ originalCobleActualStrictTransformInclusion K) := by
  let r := originalCobleActualGammaA_oldReesRatio K s t hn hp
  let A := Localization.Away (r * F K σ)
  let B := actualReesChart (J K) t
  let C := Cut (J K) t σ
  let j : SrcA K →+* A := algebraMap (SrcA K) A
  let a : Poly₂ K →+* B := algebraMap (Poly₂ K) B
  obtain ⟨ψ,hψ,hOld⟩ := original_Coble_GammaA_old_same_separator_coefficient_map K s t σ hn hp
  obtain ⟨hu,ρ,hρ⟩ := original_Coble_GammaA_same_selected_radius_localized K s t σ hn hp
  have hU : IsUnit (ψ (a σ)) :=
    Eq.mpr (congrArg IsUnit (RingHom.congr_fun hψ σ)) hu
  let φ : C →+* A := IsLocalization.Away.lift (a σ) hU
  have hφ : φ.comp (includeChart (J K) t σ) = ψ :=
    IsLocalization.Away.lift_comp (a σ) hU
  have hCoeff : φ.comp (coefficient (J K) t σ) = j.comp (F K) :=
    (congrArg (fun q : B →+* A => q.comp a) hφ).trans hψ
  refine ⟨φ,hCoeff,⟨ρ,(RingHom.congr_fun hCoeff t.val).trans hρ⟩,?_⟩
  let i := CommRingCat.ofHom (includeChart (J K) t σ)
  let f := CommRingCat.ofHom φ
  let v := CommRingCat.ofHom ψ
  let k := originalCobleOldReesAffineToGlued K t
  have hZ : i ≫ f = v := CommRingCat.hom_ext hφ
  change Spec.map f ≫ ((Spec.map i ≫ originalCobleOldReesAffineToLeft K t) ≫
    originalCobleOldLeftEmbedding K) = _
  calc
    _ = Spec.map f ≫ (Spec.map i ≫ k) :=
      congrArg (fun z => Spec.map f ≫ z) (Category.assoc _ _ _)
    _ = (Spec.map f ≫ Spec.map i) ≫ k := (Category.assoc _ _ _).symm
    _ = Spec.map (i ≫ f) ≫ k := congrArg (fun z => z ≫ k) (Spec.map_comp i f).symm
    _ = Spec.map v ≫ k := congrArg (fun z => Spec.map z ≫ k) hZ
    _ = _ := hOld

end EPIPaperISexticProj.E0AlgebraicSpecialization
