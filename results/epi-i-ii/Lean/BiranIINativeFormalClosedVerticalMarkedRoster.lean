import BiranIIOriginalFirstAffineParameterZeroFibre
import BiranIIOriginalFiniteSurfaceCenterOnOwnChart
import BiranIINativeFormalClosedFibreAffine
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! The actual residue at τ=0 is Spec k, not a horizontal Spec R
section. The same original old zero-labelled closed points pull back
to the genuine marks on Y_R, with actual closed immersion, Cartesian
arrows, exact ideal powers, pairwise disjoint support and original own
chart ranges. -/
namespace BiranII.NativeFormalClosedVerticalMarkedRoster
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart BiranII.SurjectiveKernelSquare
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

variable (k : Type u) [Field k]
local notation "R" => (PowerSeries k)
local notation "q" => (Polynomial.eval₂RingHom (PowerSeries.C : k →+* R) PowerSeries.X)
local notation "c" => (PowerSeries.constantCoeff : R →+* k)
local notation "tau" => (Spec.map (CommRingCat.ofHom q))
local notation "sigma" => (Spec.map (CommRingCat.ofHom c))
local notation "gk" => (Spec.map (CommRingCat.ofHom (algebraMap k R)))
theorem actual_native_formal_residue_over_ground :
    sigma ≫ gk = 𝟙 (Spec (CommRingCat.of k)) := by
  have h : CommRingCat.ofHom (algebraMap k R) ≫ CommRingCat.ofHom c =
      𝟙 (CommRingCat.of k) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change c (algebraMap k R a) = a
    rw [← PowerSeries.C_eq_algebraMap,PowerSeries.constantCoeff_C]
  rw [← Spec.map_comp,h,Spec.map_id]

theorem actual_native_formal_residue_parameter_cartesian :
    IsPullback sigma (𝟙 (Spec (CommRingCat.of k))) tau (parameterZero (k := k)) := by
  let ev : Polynomial k →+* k := Polynomial.evalRingHom (0 : k)
  have hCoeff : (PowerSeries.constantCoeff : R →+* k).comp q = (RingHom.id k).comp ev := by
    apply Polynomial.ringHom_ext
    · intro a
      change c (Polynomial.eval₂ (PowerSeries.C : k →+* R) PowerSeries.X (Polynomial.C a)) =
        Polynomial.eval (0 : k) (Polynomial.C a)
      rw [Polynomial.eval₂_C,PowerSeries.constantCoeff_C,Polynomial.eval_C]
    · change c (Polynomial.eval₂ (PowerSeries.C : k →+* R) PowerSeries.X Polynomial.X) =
        Polynomial.eval (0 : k) Polynomial.X
      rw [Polynomial.eval₂_X,PowerSeries.constantCoeff_X,Polynomial.eval_X]
  have hKer : RingHom.ker c = Ideal.span ({PowerSeries.X} : Set R) := by
    apply Ideal.ext
    intro a
    rw [RingHom.mem_ker,Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
  have hK : (RingHom.ker ev).map q = RingHom.ker c := by
    change (RingHom.ker (Polynomial.evalRingHom (0 : k))).map q = _
    rw [Polynomial.ker_evalRingHom,Ideal.map_span,Set.image_singleton,hKer]
    change Ideal.span ({q (Polynomial.X - Polynomial.C 0)} : Set R) =
      Ideal.span ({PowerSeries.X} : Set R)
    rw [map_zero,sub_zero]
    change Ideal.span ({Polynomial.eval₂ (PowerSeries.C : k →+* R) PowerSeries.X Polynomial.X} : Set R) =
      Ideal.span ({PowerSeries.X} : Set R)
    rw [Polynomial.eval₂_X]
  have P : IsPushout (CommRingCat.ofHom q) (CommRingCat.ofHom ev)
      (CommRingCat.ofHom c) (CommRingCat.ofHom (RingHom.id k)) :=
    isPushout_of_surjective_ker_map q ev c (RingHom.id k)
      (Polynomial.eval_surjective (0 : k))
      (fun a => ⟨PowerSeries.C a,PowerSeries.constantCoeff_C a⟩) hCoeff hK
  have H := isPullback_SpecMap_of_isPushout _ _ _ _ P
  change IsPullback sigma (Spec.map (𝟙 (CommRingCat.of k))) tau (parameterZero (k := k)) at H
  rw [Spec.map_id] at H
  exact H

theorem actual_native_formal_residue_finite :
    let _ : Algebra R k := (PowerSeries.constantCoeff : R →+* k).toAlgebra
    Module.Finite R k := by
  let _ : Algebra R k := (PowerSeries.constantCoeff : R →+* k).toAlgebra
  exact Module.Finite.of_surjective (Algebra.linearMap R k)
    (fun a => ⟨PowerSeries.C a,PowerSeries.constantCoeff_C a⟩)

theorem actual_native_formal_closed_vertical_marked_roster
    {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k))
    {ι : Type w} (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (A : ι → Type u) [∀ i, CommRing (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
    (avoid : ∀ i j, j ≠ i → Disjoint (Set.range (v i)) (Set.range (p j)))
    (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))
    (ρ : pullback π gk ⟶ pullback π (originalParameterProjection k))
    (hρY : ρ ≫ pullback.fst π (originalParameterProjection k) = pullback.fst π gk)
    (hρS : ρ ≫ pullback.snd π (originalParameterProjection k) = pullback.snd π gk ≫ tau)
    (Hρ : IsPullback ρ (pullback.snd π gk) (pullback.snd π (originalParameterProjection k)) tau)
    (s : Finset ι) (weight : ι → ℕ) :
    let YR := pullback π gk
    let m₀ := originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase)
    let J := (∏ i ∈ s, ((m₀ i).ker)^weight i).comap ρ
    ∃ m : ι → (Spec (CommRingCat.of k) ⟶ YR),
      (∀ i, IsPullback (m i) (𝟙 (Spec (CommRingCat.of k))) ρ (m₀ i) ∧
        m i ≫ pullback.fst π gk = p i ∧ m i ≫ pullback.snd π gk = sigma ∧
        IsClosedImmersion (m i) ∧ (m i).ker = (m₀ i).ker.comap ρ) ∧
      Pairwise (fun a b => Disjoint (((m a).ker).support : Set ↥YR)
        (((m b).ker).support : Set ↥YR)) ∧
      (∀ i, Set.range (m i) ⊆ ((pullback.fst π gk) ⁻¹ᵁ (v i).opensRange : Set ↥YR)) ∧
      J = ∏ i ∈ s, (m i).ker ^ weight i := by
  classical
  intro YR m₀ J
  let m (i : ι) : Spec (CommRingCat.of k) ⟶ YR :=
    pullback.lift (p i) sigma ((hbase i).trans (actual_native_formal_residue_over_ground k).symm)
  have hmY (i : ι) : m i ≫ pullback.fst π gk = p i := pullback.lift_fst _ _ _
  have hmS (i : ι) : m i ≫ pullback.snd π gk = sigma := pullback.lift_snd _ _ _
  have hOldY (i : ι) : m₀ i ≫ pullback.fst π (originalParameterProjection k) = p i :=
    pullback.lift_fst _ _ _
  have hOldS (i : ι) : m₀ i ≫ pullback.snd π (originalParameterProjection k) = parameterZero (k := k) :=
    pullback.lift_snd _ _ _
  have Hσ := actual_native_formal_residue_parameter_cartesian k
  have hM (i : ι) : m i ≫ ρ = m₀ i := by
    apply pullback.hom_ext
    · rw [Category.assoc,hρY,hmY,hOldY]
    · calc
        (m i ≫ ρ) ≫ pullback.snd π (originalParameterProjection k) =
            m i ≫ (pullback.snd π gk ≫ tau) :=
          (Category.assoc _ _ _).trans (congrArg (m i ≫ ·) hρS)
        _ = sigma ≫ tau := (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ tau) (hmS i))
        _ = parameterZero (k := k) := Hσ.w.trans (Category.id_comp _)
        _ = m₀ i ≫ pullback.snd π (originalParameterProjection k) := (hOldS i).symm
  have Hm (i : ι) : IsPullback (m i) (𝟙 (Spec (CommRingCat.of k))) ρ (m₀ i) := by
    have Houter : IsPullback (m i ≫ pullback.snd π gk) (𝟙 (Spec (CommRingCat.of k)))
        tau (m₀ i ≫ pullback.snd π (originalParameterProjection k)) := by
      rw [hmS,hOldS]
      exact Hσ
    exact Houter.of_right ((hM i).trans (Category.id_comp _).symm) Hρ.flip
  let _ : Subsingleton (Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hClosedOld (i : ι) : IsClosedImmersion (m₀ i) :=
    isClosedImmersion_of_comp_eq_id (pullback.fst π (originalParameterProjection k) ≫ π) (m₀ i)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ π) (hOldY i)).trans (hbase i)))
  have hClosed (i : ι) : IsClosedImmersion (m i) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (Hm i).flip (hClosedOld i)
  have hKer (i : ι) : (m i).ker = (m₀ i).ker.comap ρ := by
    let _ : IsClosedImmersion (m₀ i) := hClosedOld i
    rw [← (Hm i).isoPullback_hom_fst,Scheme.Hom.ker_comp_of_isIso,
      Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  have hSupp (i : ι) : (((m i).ker).support : Set ↥YR) = Set.range (m i) := by
    let _ : IsClosedImmersion (m i) := hClosed i
    rw [Scheme.Hom.support_ker,(m i).isClosedEmbedding.isClosed_range.closure_eq]
  have hVal (i : ι) (a : Spec (CommRingCat.of k)) :
      pullback.fst π gk (m i a) = p i a :=
    (Scheme.Hom.comp_apply (m i) (pullback.fst π gk) a).symm.trans
      (congrArg (fun f : Spec (CommRingCat.of k) ⟶ Y => f a) (hmY i))
  have hDisj : Pairwise (fun i j => Disjoint (((m i).ker).support : Set ↥YR)
      (((m j).ker).support : Set ↥YR)) := by
    intro i j hij
    rw [hSupp,hSupp,Set.disjoint_left]
    rintro _ ⟨a,rfl⟩ ⟨b,hb⟩
    have he : p j b = p i a :=
      (hVal j b).symm.trans ((congrArg (fun y : ↥YR => pullback.fst π gk y) hb).trans (hVal i a))
    exact Set.disjoint_left.mp (avoid i j hij.symm) (owns i ⟨a,rfl⟩) ⟨b,he⟩
  have hRange (i : ι) : Set.range (m i) ⊆
      ((pullback.fst π gk) ⁻¹ᵁ (v i).opensRange : Set ↥YR) := by
    rintro _ ⟨a,rfl⟩
    apply (Scheme.Hom.mem_preimage (pullback.fst π gk)).mpr
    apply Scheme.Hom.mem_opensRange.mpr
    rw [hVal i a]
    exact owns i ⟨a,rfl⟩
  have hJ : J = ∏ i ∈ s, (m i).ker ^ weight i := by
    change (∏ i ∈ s, ((m₀ i).ker)^weight i).comap ρ = _
    rw [Scheme.IdealSheafData.comap_prod]
    simp only [Scheme.IdealSheafData.comap_pow]
    apply Finset.prod_congr rfl
    intro i _hi
    rw [hKer i]
  exact ⟨m,fun i => ⟨Hm i,hmY i,hmS i,hClosed i,hKer i⟩,hDisj,hRange,hJ⟩

end
end BiranII.NativeFormalClosedVerticalMarkedRoster
