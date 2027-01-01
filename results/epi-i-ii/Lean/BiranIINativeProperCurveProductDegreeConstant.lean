import BiranIINativeRelativeFlatCurveDegree
import BiranIINativeFieldPointFibreDegree

/-! On the actual proper curve C, take the product with an actual integral Noetherian affine
parameter over the same K. The two literal rational parameter points give native sections on the
SAME C, with actual Cartesian fibre squares. Their restrictions of EVERY invertible sheaf on the
product have equal native Euler degree, by the proper-flat fibre degree comparison and the
common generic prime of the domain. No line-spread object or numerical descent is assumed. -/
namespace BiranII.NativeProperCurveProductDegreeConstant
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry
open BiranII.NativeOriginalFlatCurveDegree BiranII.NativeRelativeFlatCurveDegree
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_proper_curve_product_degree_constant
    (K R : Type u) [Field K] [CommRing R] [Algebra K R]
    [IsDomain R] [IsNoetherianRing R] {C : Scheme.{u}}
    [C.Over (Spec (.of K))] [IsProper (C ↘ Spec (.of K))]
    [RelativeDimensionLE 1 (C ↘ Spec (.of K))]
    (u v : R →ₐ[K] K) :
    let p := C ↘ Spec (.of K)
    let q := Spec.map (CommRingCat.ofHom (algebraMap K R))
    let Z := pullback p q
    let j := pullback.fst p q
    let r := pullback.snd p q
    let a := Spec.map (CommRingCat.ofHom u.toRingHom)
    let b := Spec.map (CommRingCat.ofHom v.toRingHom)
    ∃ j₁ j₂ : C ⟶ Z,
      j₁ ≫ j = 𝟙 C ∧ j₂ ≫ j = 𝟙 C ∧
      j₁ ≫ r = p ≫ a ∧ j₂ ≫ r = p ≫ b ∧
      IsPullback j₁ p r a ∧ IsPullback j₂ p r b ∧
      ∀ L : InvertibleSheaf Z,
        ((InvertibleSheaf.pullback j₁).obj L).eulerDegree K =
          ((InvertibleSheaf.pullback j₂).obj L).eulerDegree K := by
  classical
  intro p q Z j r a b
  let _ : Flat p := inferInstanceAs (Flat (C ↘ Spec (.of K)))
  let _ : IsProper r := inferInstanceAs (IsProper (pullback.snd p q))
  let _ : Flat r := inferInstanceAs (Flat (pullback.snd p q))
  let _ : RelativeDimensionLE 1 r := inferInstanceAs
    (RelativeDimensionLE 1 (pullback.snd p q))
  let _ : Z.Over (Spec (.of R)) := ⟨r⟩
  let _ : IsProper (Z ↘ Spec (.of R)) := inferInstanceAs (IsProper r)
  let _ : Flat (Z ↘ Spec (.of R)) := inferInstanceAs (Flat r)
  let _ : RelativeDimensionLE 1 (Z ↘ Spec (.of R)) :=
    inferInstanceAs (RelativeDimensionLE 1 r)
  let h (w : R →ₐ[K] K) := Spec.map (CommRingCat.ofHom w.toRingHom)
  have hQ (w : R →ₐ[K] K) : h w ≫ q = 𝟙 (Spec (.of K)) := by
    have hRing : CommRingCat.ofHom (algebraMap K R) ≫
        CommRingCat.ofHom w.toRingHom = 𝟙 (CommRingCat.of K) := by
      apply CommRingCat.hom_ext
      ext x
      exact w.commutes x
    change Spec.map (CommRingCat.ofHom w.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K R)) = _
    rw [← Spec.map_comp,hRing,Spec.map_id]
  let J (w : R →ₐ[K] K) : C ⟶ Z := pullback.lift (𝟙 C) (p ≫ h w) (by
    rw [Category.id_comp,Category.assoc,hQ w,Category.comp_id])
  have hJ (w : R →ₐ[K] K) : J w ≫ j = 𝟙 C := pullback.lift_fst _ _ _
  have hR (w : R →ₐ[K] K) : J w ≫ r = p ≫ h w := pullback.lift_snd _ _ _
  have H (w : R →ₐ[K] K) : IsPullback (J w) p r (h w) := by
    have H₀ : IsPullback (J w ≫ j) p p (h w ≫ q) := by
      rw [hJ w,hQ w]
      exact IsPullback.id_horiz p
    exact H₀.of_right (hR w) (IsPullback.of_hasPullback p q)
  refine ⟨J u,J v,hJ u,hJ v,hR u,hR v,H u,H v,?_⟩
  intro L
  let P (w : R →ₐ[K] K) : PrimeSpectrum R :=
    ⟨RingHom.ker w.toRingHom,RingHom.ker_isPrime w.toRingHom⟩
  have hRead (w : R →ₐ[K] K) :
      ((InvertibleSheaf.pullback (J w)).obj L).eulerDegree K =
      originalFibreDegree (R := R) (X := Z) L (P w) := by
    let F := pullback r (h w)
    let f := pullback.fst r (h w)
    let rF := pullback.snd r (h w)
    let _ : F.Over (Spec (.of K)) := ⟨rF⟩
    let e : C ≅ F := (H w).isoPullback
    have heF : e.hom ≫ f = J w := (H w).isoPullback_hom_fst
    have heP : e.hom ≫ rF = p := (H w).isoPullback_hom_snd
    have heP' : e.hom ≫ (F ↘ Spec (.of K)) = C ↘ Spec (.of K) := by
      change e.hom ≫ rF = p
      exact heP
    let A := LineBundleClass.mk L
    have hDeg : LineBundleClass.eulerDegree K
        (LineBundleClass.pullback e.hom (LineBundleClass.pullback f A)) =
        LineBundleClass.eulerDegree K (LineBundleClass.pullback f A) :=
      LineBundleClass.eulerDegree_pullback_of_isIso (k := K) (X := F) (Y := C)
        e.hom heP' _
    rw [LineBundleClass.pullback_comp,heF] at hDeg
    have hIso :
        ((InvertibleSheaf.pullback (J w)).obj L).eulerDegree K =
        ((InvertibleSheaf.pullback f).obj L).eulerDegree K := by
      simpa only [A,LineBundleClass.pullback_mk,LineBundleClass.eulerDegree_mk] using hDeg
    exact hIso.trans (BiranII.NativeFieldPointFibreDegree.actual_native_field_point_fibre_degree
      (R := R) (K := K) (X := Z) w.toRingHom L)
  have hConst := (actual_native_proper_flat_relative_curve_degree_locallyConstant
    (R := R) (X := Z) L).2
  exact (hRead u).trans ((hConst ⊥ (P u) bot_le).symm.trans
    ((hConst ⊥ (P v) bot_le).trans (hRead v).symm))

end
end BiranII.NativeProperCurveProductDegreeConstant
