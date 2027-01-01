import EPIPaperISexticOriginalCobleAffineConductor
import Mathlib.RingTheory.Localization.Away.Basic

/-! The same actual native left Rees chart receives the original normalization
of the A affine sextic when its index generates the extended conductor.
The ring map is surjective and the induced scheme arrow commutes over the
actual affine plane. There is no identification with Γ in this module. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev originalCobleAffineNormalizationFromPlane : Poly₂ K →+* SrcA K :=
  (actualImageFactorRing K).comp (originalCobleAffinePlaneQuotient K)

variable (t : actualReesIndex (OriginalCobleOldCoordinateCenter K))

private def originalCobleConductorAffineChartAlgHom
    (hn : originalCobleAffineNormalizationFromPlane K t.val ≠ 0)
    (hp : (OriginalCobleOldCoordinateCenter K).map (originalCobleAffineNormalizationFromPlane K) =
      Ideal.span {originalCobleAffineNormalizationFromPlane K t.val}) :
    let _ : Algebra (Poly₂ K) (SrcA K) := (originalCobleAffineNormalizationFromPlane K).toAlgebra
    (OriginalCobleOldCoordinateCenter K).affineBlowup t.val (Localization.Away t.val) →ₐ[Poly₂ K] SrcA K := by
  let F := originalCobleAffineNormalizationFromPlane K
  let J := OriginalCobleOldCoordinateCenter K
  let _ : Algebra (Poly₂ K) (SrcA K) := F.toAlgebra
  let _ : IsDomain (Localization.Away (Polynomial.X : Polynomial K)) :=
    Localization.Away.isDomain Polynomial.X_ne_zero
  let _ : IsDomain (SrcA K) :=
    Function.Injective.isDomain (AChart_gm K).toRingHom (AChart_gm K).injective
  change J.affineBlowup t.val (Localization.Away t.val) →ₐ[Poly₂ K] SrcA K
  exact Ideal.affineBlowupLift J t.val (Localization.Away t.val) hp.le
    (show IsLeftRegular (F t.val) from fun _ _ h => mul_left_cancel₀ hn h)

def originalCobleConductorReesChartRingHom
    (hn : originalCobleAffineNormalizationFromPlane K t.val ≠ 0)
    (hp : (OriginalCobleOldCoordinateCenter K).map (originalCobleAffineNormalizationFromPlane K) =
      Ideal.span {originalCobleAffineNormalizationFromPlane K t.val}) :
    actualReesChart (OriginalCobleOldCoordinateCenter K) t →+* SrcA K :=
  let _ : Algebra (Poly₂ K) (SrcA K) := (originalCobleAffineNormalizationFromPlane K).toAlgebra
  let e : actualReesChart (OriginalCobleOldCoordinateCenter K) t ≃ₐ[Poly₂ K]
      (OriginalCobleOldCoordinateCenter K).affineBlowup t.val (Localization.Away t.val) :=
    reesAlgebra.awayEquivAffineBlowup (Localization.Away t.val) t.property.1
  ((originalCobleConductorAffineChartAlgHom K t hn hp).comp e.toAlgHom).toRingHom

variable (hn : originalCobleAffineNormalizationFromPlane K t.val ≠ 0)
variable (hp : (OriginalCobleOldCoordinateCenter K).map (originalCobleAffineNormalizationFromPlane K) =
  Ideal.span {originalCobleAffineNormalizationFromPlane K t.val})

theorem originalCobleConductorReesChartRingHom_coeff :
    (originalCobleConductorReesChartRingHom K t hn hp).comp
      (algebraMap (Poly₂ K) (actualReesChart (OriginalCobleOldCoordinateCenter K) t)) =
        originalCobleAffineNormalizationFromPlane K := by
  let _ : Algebra (Poly₂ K) (SrcA K) := (originalCobleAffineNormalizationFromPlane K).toAlgebra
  let e : actualReesChart (OriginalCobleOldCoordinateCenter K) t ≃ₐ[Poly₂ K]
      (OriginalCobleOldCoordinateCenter K).affineBlowup t.val (Localization.Away t.val) :=
    reesAlgebra.awayEquivAffineBlowup (Localization.Away t.val) t.property.1
  let v := (originalCobleConductorAffineChartAlgHom K t hn hp).comp e.toAlgHom
  apply RingHom.ext
  intro a
  exact v.commutes a

theorem originalCobleConductorReesChartRingHom_surjective :
    Function.Surjective (originalCobleConductorReesChartRingHom K t hn hp) := by
  let R := Poly₂ K
  let B := SrcA K
  let q := originalCobleAffinePlaneQuotient K
  let f := actualImageFactorRing K
  let F := originalCobleAffineNormalizationFromPlane K
  let J := OriginalCobleOldCoordinateCenter K
  let I := originalCobleAffineConductor K
  let _ : Algebra R B := F.toAlgebra
  let _ : IsDomain (Localization.Away (Polynomial.X : Polynomial K)) :=
    Localization.Away.isDomain Polynomial.X_ne_zero
  let _ : IsDomain B := Function.Injective.isDomain (AChart_gm K).toRingHom (AChart_gm K).injective
  let e : actualReesChart J t ≃ₐ[R] J.affineBlowup t.val (Localization.Away t.val) :=
    reesAlgebra.awayEquivAffineBlowup (Localization.Away t.val) t.property.1
  let g : J.affineBlowup t.val (Localization.Away t.val) →ₐ[R] B :=
    originalCobleConductorAffineChartAlgHom K t hn hp
  intro b
  have ha : q t.val ∈ I := by
    change t.val ∈ (originalCobleAffineConductor K).comap (originalCobleAffinePlaneQuotient K)
    rw [originalCobleAffineConductor_comap K]
    exact t.property.1
  have h := (originalCobleAffineConductor_mem_iff K (q t.val)).mp ha
  obtain ⟨z,hz⟩ := h b
  have hzI : z ∈ I := (originalCobleAffineConductor_mem_iff K z).mpr fun d => by
    obtain ⟨w,hw⟩ := h (b*d)
    exact ⟨w,hw.trans ((mul_assoc (f (q t.val)) b d).symm.trans
      (congrArg (fun x : B => x*d) hz.symm))⟩
  obtain ⟨i,hi⟩ := (show Function.Surjective q from Ideal.Quotient.mk_surjective) z
  have hiJ : i ∈ J := by
    have hmem : i ∈ (originalCobleAffineConductor K).comap (originalCobleAffinePlaneQuotient K) :=
      (show q i ∈ I from hi.symm ▸ hzI)
    exact (congrArg (fun L : Ideal (Poly₂ K) => i ∈ L)
      (originalCobleAffineConductor_comap K)).mp hmem
  let c : J.affineBlowup t.val (Localization.Away t.val) :=
    ⟨TauCeti.Localization.divBy i t.val, Ideal.divBy_mem_affineBlowup hiJ⟩
  refine ⟨e.symm c,?_⟩
  change g (e (e.symm c)) = b
  rw [e.apply_symm_apply]
  have hc : F t.val * g c = F i := Ideal.algebraMap_mul_algHom_divBy g hiJ
  exact mul_left_cancel₀ hn (hc.trans ((congrArg f hi).trans hz))

theorem originalCobleConductorReesChart_over_affine :
    (Spec.map (CommRingCat.ofHom (originalCobleConductorReesChartRingHom K t hn hp)) ≫
      originalCobleOldReesAffineToLeft K t) ≫
      actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K) =
        Spec.map (CommRingCat.ofHom (originalCobleAffineNormalizationFromPlane K)) := by
  let J := OriginalCobleOldCoordinateCenter K
  let F := originalCobleAffineNormalizationFromPlane K
  let a := originalCobleOldReesAffineToLeft K t
  let p := actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)
  let φ := CommRingCat.ofHom (algebraMap (Poly₂ K) (actualReesChart J t))
  let ψ := CommRingCat.ofHom (originalCobleConductorReesChartRingHom K t hn hp)
  have hap : a ≫ p = Spec.map φ := reesActualChart_awayι_projToBaseSpec J t
  have hcomp : φ ≫ ψ = CommRingCat.ofHom F := by
    apply CommRingCat.hom_ext
    exact originalCobleConductorReesChartRingHom_coeff K t hn hp
  calc
    (Spec.map ψ ≫ a) ≫ p = Spec.map ψ ≫ (a ≫ p) := Category.assoc _ _ _
    _ = Spec.map ψ ≫ Spec.map φ := congrArg (fun g => Spec.map ψ ≫ g) hap
    _ = Spec.map (φ ≫ ψ) := (Spec.map_comp φ ψ).symm
    _ = Spec.map (CommRingCat.ofHom F) := congrArg Spec.map hcomp

end EPIPaperISexticProj.E0AlgebraicSpecialization
