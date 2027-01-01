import BiranIINativeOriginalFiniteDvrClosedPrimeFieldReadback
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Actual original II Prop2.1: the central fibre after the finite
extension trait is the same original central fibre over the actual
canonical native closed-point prime-field iso, including both maps
to original X and its fixed original closed-point field. This
preserves original component ideals and marks via one native iso.
No independent re-selection of central fibre or points. -/
namespace BiranII.NativeOriginalTraitCentralFibreComparison
open IsLocalRing AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_original_trait_central_fibre_comparison
    (R C : Type u) [CommRing R] [IsLocalRing R] [IsAlgClosed (ResidueField R)]
    [CommRing C] [Algebra R C] [Module.Finite R C]
    (Q : Ideal C) [Q.IsMaximal]
    (hb : IsLocalHom ((algebraMap C (Localization.AtPrime Q)).comp (algebraMap R C)))
    {X : Scheme.{u}} (r : X ⟶ Spec (CommRingCat.of R)) :
    let D := Localization.AtPrime Q
    let b := (algebraMap C D).comp (algebraMap R C)
    let kR := (maximalIdeal R).ResidueField
    let kD := (maximalIdeal D).ResidueField
    let aR := Spec.map (CommRingCat.ofHom (algebraMap R kR))
    let aD := Spec.map (CommRingCat.ofHom (algebraMap D kD))
    let t := Spec.map (CommRingCat.ofHom b)
    let _X_D := pullback r t
    let pD := pullback.snd r t
    let X₀ := pullback r aR
    let X_D₀ := pullback pD aD
    ∃ (e : kR ≃+* kD) (w : X_D₀ ≅ X₀),
      e.toRingHom.comp (algebraMap R kR) = (algebraMap D kD).comp b ∧
      w.hom ≫ pullback.fst r aR = pullback.fst pD aD ≫ pullback.fst r t ∧
      w.hom ≫ pullback.snd r aR =
        pullback.snd pD aD ≫ Spec.map (CommRingCat.ofHom e.toRingHom) := by
  intro D b kR kD aR aD t _X_D pD X₀ X_D₀
  obtain ⟨e,he,hSpec⟩ :=
    BiranII.NativeOriginalFiniteDvrClosedPrimeFieldReadback.actual_native_original_finite_dvr_closed_prime_field_readback
      R C Q hb
  let s := Spec.map (CommRingCat.ofHom e.toRingHom)
  have hs : s ≫ aR = aD ≫ t := hSpec
  let j : X_D₀ ⟶ X := pullback.fst pD aD ≫ pullback.fst r t
  let p : X_D₀ ⟶ Spec (CommRingCat.of kD) := pullback.snd pD aD
  have hOuter : IsPullback j p r (s ≫ aR) := by
    rw [hs]
    exact (IsPullback.of_hasPullback pD aD).paste_horiz (IsPullback.of_hasPullback r t)
  have hCond : j ≫ r = (p ≫ s) ≫ aR :=
    hOuter.w.trans (Category.assoc _ _ _).symm
  let w : X_D₀ ⟶ X₀ := pullback.lift j (p ≫ s) hCond
  have hw : w ≫ pullback.fst r aR = j := pullback.lift_fst _ _ _
  have hp : w ≫ pullback.snd r aR = p ≫ s := pullback.lift_snd _ _ _
  have hOuter' : IsPullback (w ≫ pullback.fst r aR) p r (s ≫ aR) := by
    rw [hw]
    exact hOuter
  have H : IsPullback w p (pullback.snd r aR) s :=
    hOuter'.of_right hp (IsPullback.of_hasPullback r aR)
  let _ : IsIso s :=
    inferInstanceAs (IsIso (Spec.map (RingEquiv.toCommRingCatIso e).hom))
  let _ : IsIso w := H.isIso_fst_of_isIso
  exact ⟨e,asIso w,he,hw,hp⟩

end
end BiranII.NativeOriginalTraitCentralFibreComparison
