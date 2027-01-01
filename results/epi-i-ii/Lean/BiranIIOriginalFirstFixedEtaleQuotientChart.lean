import BiranIISurjectiveKernelSquare
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! Rigid quotient chart data, preserving the actual quotient map into
the native uncut chart and the étale base change arrow. -/
namespace BiranII.OriginalFirstFixedEtaleQuotientChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.SurjectiveKernelSquare
set_option autoImplicit false
noncomputable section
universe u

structure FixedEtaleQuotientChart
    {P H : Type u} [CommRing P] [CommRing H] (η : P →+* H) (I : Ideal P) (J : Ideal H) where
  θ : (P ⧸ I) →+* (H ⧸ J)
  cartesian :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))
      (Spec.map (CommRingCat.ofHom θ))
      (Spec.map (CommRingCat.ofHom η))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
  étale : Etale (Spec.map (CommRingCat.ofHom θ))

def fixedEtaleQuotientChartOfMap
    {P H : Type u} [CommRing P] [CommRing H] (η : P →+* H)
    (I : Ideal P) (J : Ideal H) (hIJ : I.map η = J)
    (hEt : Etale (Spec.map (CommRingCat.ofHom η))) :
    FixedEtaleQuotientChart η I J := by
  have hle : I ≤ J.comap η := (Ideal.map_le_iff_le_comap).mp hIJ.le
  let θ : (P ⧸ I) →+* (H ⧸ J) := Ideal.quotientMap J η hle
  let i₀ : P →+* P ⧸ I := Ideal.Quotient.mk I
  let j₀ : H →+* H ⧸ J := Ideal.Quotient.mk J
  have hcomm : j₀.comp η = θ.comp i₀ := (Ideal.quotientMap_comp_mk hle).symm
  have hker : (RingHom.ker i₀).map η = RingHom.ker j₀ := by
    change (RingHom.ker (Ideal.Quotient.mk I)).map η = RingHom.ker (Ideal.Quotient.mk J)
    rw [Ideal.mk_ker, Ideal.mk_ker, hIJ]
  have hpush : IsPushout (CommRingCat.ofHom η) (CommRingCat.ofHom i₀)
      (CommRingCat.ofHom j₀) (CommRingCat.ofHom θ) :=
    isPushout_of_surjective_ker_map η i₀ j₀ θ
      Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective hcomm hker
  have Hθ : IsPullback (Spec.map (CommRingCat.ofHom j₀)) (Spec.map (CommRingCat.ofHom θ))
      (Spec.map (CommRingCat.ofHom η)) (Spec.map (CommRingCat.ofHom i₀)) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ hpush
  exact ⟨θ, Hθ, MorphismProperty.of_isPullback (P := @Etale) Hθ hEt⟩

end
end BiranII.OriginalFirstFixedEtaleQuotientChart
