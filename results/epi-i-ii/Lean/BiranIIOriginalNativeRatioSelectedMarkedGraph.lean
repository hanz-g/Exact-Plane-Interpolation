import BiranIIOriginalNativePrunedTauRatioEtale
import BiranIIOriginalPrunedTauNativeRelativeMarkedLift
import BiranIIOriginalRatioPlaneBaseChange
import BiranIISelectedEtaleGraphPullback

/-! Select the true native relative ratio branch through the original marked
lift before composing it with the actual global relative chart map. -/
namespace BiranII.OriginalNativeRatioSelectedMarkedGraph
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalNativePrunedMarkedLift
open BiranII.OriginalNativeTauTensorForward BiranII.OriginalNativeTauTensorReverse
open BiranII.OriginalNativePrunedTauRatioCartesian BiranII.OriginalNativePrunedTauRatioEtale
open BiranII.OriginalPrunedTauNativeRelativeMarkedLift
open BiranII.OriginalRatioPlaneBaseChange BiranII.SelectedEtaleGraphPullback
set_option autoImplicit false
noncomputable section
universe u

variable {k A R : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing R] [Algebra k R]
variable (J : Ideal (Polynomial A)) (g : Polynomial A →+* R)
variable (hJ : J.map g = Ideal.span ({g Polynomial.X} : Set R))
variable (hreg : IsLeftRegular (g Polynomial.X))
variable (d : A) (hu : IsUnit (g (Polynomial.C d)))
variable (coord : AxisPolynomial k →ₐ[k] A)
variable (ha : ∀ i : Fin 2, Polynomial.C (coord (MvPolynomial.X i)) ∈ J)
variable [Algebra (AxisPolynomial k) (Localization.Away d)]
variable (t : R) (axes : Fin 2 → R)
variable (hParam : g.comp (Polynomial.mapRingHom (algebraMap k A)) =
  Polynomial.eval₂RingHom (algebraMap k R) t)
variable (hAxes : ∀ i, g (Polynomial.C (coord (MvPolynomial.X i))) =
  g Polynomial.X * axes i)

theorem actual_original_native_ratio_selected_marked_graph
    (hJloc : J.map (Polynomial.mapRingHom (algebraMap A (Localization.Away d))) =
      BiranII.OriginalNativeTauTensorEquiv.nativePrunedTauLocalizedCentre (k := k) d)
    (hx : (Polynomial.X : Polynomial A) ∈ J)
    (hD : algebraMap (AxisPolynomial k) (Localization.Away d) =
      (algebraMap A (Localization.Away d)).comp coord.toRingHom)
    [hCoord : Etale (Spec.map (CommRingCat.ofHom coord.toRingHom))] :
    let N : CommRingCat.{u} := CommRingCat.of (NativeMarkPruned J d)
    let Q : CommRingCat.{u} := CommRingCat.of (RelativeRatios k)
    let P : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin 2) R)
    let S : Scheme.{u} := Spec (CommRingCat.of R)
    let a : Spec N ⟶ Spec Q := originalNativePrunedTauRatioArrow J d coord ha
    let b : Spec P ⟶ Spec Q := Spec.map (CommRingCat.ofHom
      (MvPolynomial.map (σ := Fin 2) (Polynomial.eval₂RingHom (algebraMap k R) t)))
    let e : pullback a b ⟶ Spec P := pullback.snd a b
    let γ : S ⟶ Spec P := Spec.map (CommRingCat.ofHom (MvPolynomial.eval axes))
    let s : S ⟶ pullback a b :=
      originalPrunedTauNativeRelativeMarkedLift J g hJ hreg d hu coord ha t axes hParam hAxes
    ∃ (U : (pullback a b).Opens) (sU : S ⟶ U.toScheme),
      sU ≫ U.ι = s ∧ IsPullback sU (𝟙 S) (U.ι ≫ e) γ ∧
        Etale (U.ι ≫ e) ∧ Flat (U.ι ≫ e) := by
  intro N Q P S a b e γ s
  let Z : CommRingCat.{u} := CommRingCat.of (Localization.Away d)
  let C : CommRingCat.{u} := CommRingCat.of (AxisPolynomial k)
  let c : C ⟶ Z :=
    @CommRingCat.ofHom (AxisPolynomial k) (Localization.Away d) _ _
      (algebraMap (AxisPolynomial k) (Localization.Away d))
  let _ : Etale (Spec.map (CommRingCat.ofHom coord.toRingHom)) := hCoord
  have hc : Etale (Spec.map c) := actual_original_localized_coordinate_etale d coord hD
  have hf : Flat (Spec.map c) := (Etale.iff_flat_and_formallyUnramified.mp hc).1
  have hf' : (algebraMap (AxisPolynomial k) (Localization.Away d)).Flat :=
    Flat.SpecMap_iff.mp hf
  let _ : Module.Flat (AxisPolynomial k) (Localization.Away d) :=
    RingHom.flat_algebraMap_iff.mp hf'
  have haE : Etale a := actual_original_native_pruned_tau_ratio_etale d coord J hJloc hx ha hD
  have Hratio : IsPullback (pullback.fst a b) e a b := IsPullback.of_hasPullback a b
  let _ : Etale e := MorphismProperty.of_isPullback (P := @Etale) Hratio haE
  have haAff : IsAffineHom a := inferInstanceAs (IsAffineHom
    (originalNativePrunedTauRatioArrow J d coord ha))
  let _ : IsAffineHom e := MorphismProperty.of_isPullback (P := @IsAffineHom) Hratio haAff
  let _ : IsSeparated e := IsSeparated.of_isAffineHom e
  let _ : IsClosedImmersion γ := actual_original_ratio_plane_graph_closed axes
  have hs : s ≫ e = γ :=
    (actual_original_pruned_tau_native_relative_marked_lift_projections J g hJ hreg d hu
      coord ha t axes hParam hAxes).2
  let U : (pullback a b).Opens := selectedGraphOpen e γ s hs
  let sU : S ⟶ U.toScheme := selectedSectionToGraphOpen e γ s hs
  have hsU : sU ≫ U.ι = s := selected_section_to_open_comp_inclusion e γ s hs
  have H : IsPullback sU (𝟙 S) (U.ι ≫ e) γ := selected_graph_actual_pullback e γ s hs
  have hη : Etale (U.ι ≫ e) := inferInstance
  exact ⟨U, sU, hsU, H, hη, (Etale.iff_flat_and_formallyUnramified.mp hη).1⟩

end
end BiranII.OriginalNativeRatioSelectedMarkedGraph
