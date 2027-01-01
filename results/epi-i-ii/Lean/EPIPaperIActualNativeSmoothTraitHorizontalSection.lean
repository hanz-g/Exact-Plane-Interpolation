import BiranIIPowerSeriesAdicCompleteWarm
import Mathlib.RingTheory.Smooth.AdicCompletion
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section

/-! A horizontal section through the specified closed-fibre rational point
of an affine smooth-relative-curve chart of the same trait family.
This lifts through the full X-adic completion, not a bounded thickening,
and proves the literal kernel is relative effective Cartier. -/
namespace EPI.NativeSmoothTraitHorizontalSection
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open BiranII.PowerSeriesAdicCompleteWarm
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_smooth_trait_ring_section
    {k A : Type u} [Field k] [CommRing A]
    (β : PowerSeries k →+* A) (r : A →+* k)
    (hβ : β.FormallySmooth)
    (hr : r.comp β = PowerSeries.constantCoeff) :
    ∃ g : A →+* PowerSeries k,
      g.comp β = RingHom.id (PowerSeries k) ∧
      PowerSeries.constantCoeff.comp g = r := by
  let S := PowerSeries k
  let X : S := PowerSeries.X
  let I : Ideal S := Ideal.span ({X} : Set S)
  let _ : Algebra S A := β.toAlgebra
  let _ : Algebra S S := (RingHom.id S).toAlgebra
  let _ : Algebra.FormallySmooth S A := hβ.toAlgebra
  let _ : IsAdicComplete I S := actual_powerSeries_Xadic_complete k
  let f : A →ₐ[S] S ⧸ I :=
    { toRingHom := (Ideal.Quotient.mk I).comp ((PowerSeries.C : k →+* S).comp r)
      commutes' := by
        intro x
        change Ideal.Quotient.mk I (PowerSeries.C (r (β x))) = Ideal.Quotient.mk I x
        have hrx : r (β x) = PowerSeries.constantCoeff x := RingHom.congr_fun hr x
        apply Ideal.Quotient.eq.mpr
        change PowerSeries.C (r (β x)) - x ∈ Ideal.span ({X} : Set S)
        rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub,
          PowerSeries.constantCoeff_C, hrx, sub_self] }
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  refine ⟨g.toRingHom,?_ ,?_⟩
  · apply RingHom.ext
    intro x
    exact g.commutes x
  · apply RingHom.ext
    intro x
    have h : Ideal.Quotient.mk I (g x) =
        Ideal.Quotient.mk I (PowerSeries.C (r x)) :=
      congrArg (fun F : A →ₐ[S] S ⧸ I => F x) hg
    have hm : g x - PowerSeries.C (r x) ∈ I := Ideal.Quotient.eq.mp h
    change g x - PowerSeries.C (r x) ∈ Ideal.span ({X} : Set S) at hm
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub,
      PowerSeries.constantCoeff_C, sub_eq_zero] at hm
    exact hm

theorem actual_native_smooth_trait_horizontal_section
    (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of (PowerSeries k))) [IsSeparated p]
    (U : X.Opens) [IsAffine U.toScheme]
    [SmoothOfRelativeDimension 1 (U.ι ≫ p)]
    (q : Spec (CommRingCat.of k) ⟶ U.toScheme)
    (hq : q ≫ U.ι ≫ p =
      Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PowerSeries k →+* k))) :
    ∃ l : Spec (CommRingCat.of (PowerSeries k)) ⟶ U.toScheme,
      Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PowerSeries k →+* k)) ≫ l = q ∧
      (l ≫ U.ι) ≫ p = 𝟙 _ ∧
      Set.range (l ≫ U.ι) ⊆ U ∧
      (l ≫ U.ι).ker.IsRelativeEffectiveCartier p := by
  let B := CommRingCat.of (PowerSeries k)
  let C := CommRingCat.of k
  let c : B ⟶ C := CommRingCat.ofHom PowerSeries.constantCoeff
  let A : CommRingCat.{u} := Γ(U.toScheme, ⊤)
  let e : U.toScheme ≅ Spec A := U.toScheme.isoSpec
  let β : B ⟶ A := Spec.preimage (e.inv ≫ U.ι ≫ p)
  let r : A ⟶ C := Spec.preimage (q ≫ e.hom)
  have hβmap : Spec.map β = e.inv ≫ U.ι ≫ p := Spec.map_preimage _
  have hrmap : Spec.map r = q ≫ e.hom := Spec.map_preimage _
  have hrCat : β ≫ r = c := by
    apply Spec.map_injective
    rw [Spec.map_comp, hrmap, hβmap]
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hq
  have hr : r.hom.comp β.hom = PowerSeries.constantCoeff :=
    congrArg CommRingCat.Hom.hom hrCat
  have : Smooth (U.ι ≫ p) := SmoothOfRelativeDimension.smooth 1 (U.ι ≫ p)
  have hSm : Smooth (Spec.map β) := by
    rw [hβmap]
    infer_instance
  have hβ : β.hom.Smooth :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mp hSm
  obtain ⟨g,hg,hrg⟩ :=
    actual_native_smooth_trait_ring_section β.hom r.hom hβ.formallySmooth hr
  let G : A ⟶ B := CommRingCat.ofHom g
  have hgCat : β ≫ G = 𝟙 B :=
    ConcreteCategory.hom_ext _ _ (RingHom.congr_fun hg)
  have hrgCat : G ≫ c = r :=
    ConcreteCategory.hom_ext _ _ (RingHom.congr_fun hrg)
  let F : Spec B ⟶ Spec A := Spec.map G
  let l : Spec B ⟶ U.toScheme := F ≫ e.inv
  let T : Spec B ⟶ X := l ≫ U.ι
  have hFbase : F ≫ Spec.map β = 𝟙 (Spec B) := by
    change Spec.map G ≫ Spec.map β = 𝟙 (Spec B)
    rw [← Spec.map_comp, hgCat, Spec.map_id]
  have hbase : T ≫ p = 𝟙 (Spec B) := by
    rw [hβmap] at hFbase
    simpa only [T,l,Category.assoc] using hFbase
  have hFres : Spec.map c ≫ F = q ≫ e.hom := by
    change Spec.map c ≫ Spec.map G = q ≫ e.hom
    rw [← Spec.map_comp, hrgCat, hrmap]
  have hres : Spec.map c ≫ l = q := by
    calc
      Spec.map c ≫ l = (Spec.map c ≫ F) ≫ e.inv := by simp only [l,Category.assoc]
      _ = q := by rw [hFres,Category.assoc,e.hom_inv_id,Category.comp_id]
  have hRange : Set.range T ⊆ U := by
    rintro _ ⟨x,rfl⟩
    change U.ι (l x) ∈ U
    exact (l x).property
  have : IsClosedImmersion T := T.isClosedImmersion_of_comp_eq_id hbase
  have hCart : T.ker.IsRelativeEffectiveCartier p :=
    AlgebraicGeometry.Scheme.Hom.isRelativeEffectiveCartier_ker_of_comp_eq_id (f := p) T hbase U hRange
  exact ⟨l,hres,hbase,hRange,hCart⟩

end
end EPI.NativeSmoothTraitHorizontalSection
