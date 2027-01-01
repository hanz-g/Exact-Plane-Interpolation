import BiranIINativeFiniteResidueMarkedFatLineFinite
import BiranIINativeFormalClosedVerticalMarkedRoster
import EPIActualNativeFrameTransport
import BiranIINativeClosedIdealLineExact
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! On the actual Y_R=Y×Spec k[[τ]], the weighted vertical closed
marks are the original labelled k-points of the τ=0 fibre. Their
native fat target Γ is finite over R, via literal residue maps on
pulled affine charts. The true closed ideal short exact row gives
finite H¹ of the weighted base line from finite H¹ of its unweighted
pullback DR. This is the exact base supplied to first codim3 Rees DI,
not a statement about that DI or its higher pushforwards. -/
namespace BiranII.NativeFormalClosedVerticalWeightedHOneFinite
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart BiranII.NativeFormalClosedVerticalMarkedRoster
open BiranII.NativeFiniteResidueMarkedFatLineFinite
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedIdealLineExact BiranII.NativeIdealLineMultiplication
open EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
private theorem actual_finite_residue_affine_marked_sections_finite
    (L B : Type u) [CommRing L] [CommRing B] [IsLocalRing B] [Algebra L B]
    [Module.Finite L B] {T : Scheme.{u}}
    (rT : T ⟶ Spec (CommRingCat.of L)) [LocallyOfFiniteType rT]
    {ν : Type w} (s : Finset ν) (m : ν → (Spec (CommRingCat.of B) ⟶ T))
    [∀ a, IsClosedImmersion (m a)]
    (hm : ∀ a, m a ≫ rT = Spec.map (CommRingCat.ofHom (algebraMap L B)))
    (U : ν → T.affineOpens)
    (hRange : ∀ a, Set.range (m a) ⊆ ((U a).val : Set ↥T))
    (weight : ν → ℕ) (K : T.IdealSheafData)
    (hK : K = ∏ a ∈ s, (m a).ker ^ weight a)
    (hd : Pairwise (fun a b => Disjoint (((m a).ker).support : Set ↥T)
      (((m b).ker).support : Set ↥T)))
    (Q : T.Modules) (hQ : HasNativeCofinalFrames Q) :
    let _ : T.Over (Spec (CommRingCat.of L)) := ⟨rT⟩
    Module.Finite L Γ(nativePushPullLine K.subschemeι Q,⊤) := by
  let _ : T.Over (Spec (CommRingCat.of L)) := ⟨rT⟩
  let C (a : ν) : Type u := Γ(T,(U a).val)
  let _ : ∀ a, CommRing (C a) := fun a => inferInstanceAs (CommRing Γ(T,(U a).val))
  let v (a : ν) : Spec (CommRingCat.of (C a)) ⟶ T := (U a).property.fromSpec
  let _ : ∀ a, IsOpenImmersion (v a) := fun a =>
    IsAffineOpen.isOpenImmersion_fromSpec (U a).property
  let b (a : ν) : CommRingCat.of L ⟶ CommRingCat.of (C a) :=
    Spec.preimage (v a ≫ rT)
  let _ : ∀ a, Algebra L (C a) := fun a => (b a).hom.toAlgebra
  have hv (a : ν) : v a ≫ rT = Spec.map (CommRingCat.ofHom (algebraMap L (C a))) := by
    change v a ≫ rT = Spec.map (b a)
    exact (Spec.map_preimage _).symm
  let _ : ∀ a, Algebra.FiniteType L (C a) := fun a => by
    have hFt : LocallyOfFiniteType (v a ≫ rT) := inferInstance
    rw [hv a] at hFt
    exact RingHom.finiteType_algebraMap.1
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 hFt)
  have hp (a : ν) : Set.range (m a) ⊆ Set.range (v a) := by
    change Set.range (m a) ⊆ Set.range (U a).property.fromSpec
    rw [(U a).property.range_fromSpec]
    exact hRange a
  let z (a : ν) : CommRingCat.of (C a) ⟶ CommRingCat.of B :=
    Spec.preimage (IsOpenImmersion.lift (v a) (m a) (hp a))
  have hz (a : ν) : Spec.map (z a) ≫ v a = m a :=
    (congrArg (fun f : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of (C a)) =>
      f ≫ v a) (Spec.map_preimage (IsOpenImmersion.lift (v a) (m a) (hp a)))).trans
      (IsOpenImmersion.lift_fac (v a) (m a) (hp a))
  have hb (a : ν) : b a ≫ z a = CommRingCat.ofHom (algebraMap L B) := by
    apply Spec.map_injective
    rw [Spec.map_comp]
    have hv' : v a ≫ rT = Spec.map (b a) := hv a
    rw [← hv',← Category.assoc,hz,hm]
  let r (a : ν) : C a →ₐ[L] B := by
    let zRing : C a →+* B := (z a).hom
    have hRing : zRing.comp (algebraMap L (C a)) = algebraMap L B :=
      (CommRingCat.hom_comp (b a) (z a)).symm.trans
        (congrArg (fun f : CommRingCat.of L ⟶ CommRingCat.of B => f.hom) (hb a))
    refine { zRing with commutes' := ?_ }
    intro x
    change zRing.toFun ((algebraMap L (C a)).toFun x) = algebraMap L B x
    exact congrArg (fun f : L →+* B => f.toFun x) hRing
  have hmark (a : ν) : Spec.map (CommRingCat.ofHom (r a).toRingHom) ≫ v a = m a := by
    change Spec.map (z a) ≫ v a = m a
    exact hz a
  exact actual_native_finite_residue_marked_weighted_line_sections_finite L B s m C v hv r hmark hd weight K hK Q hQ

variable (k : Type u) [Field k]
local notation "R" => (PowerSeries k)
local notation "q" => (Polynomial.eval₂RingHom (PowerSeries.C : k →+* R) PowerSeries.X)
local notation "tau" => (Spec.map (CommRingCat.ofHom q))
local notation "gk" => (Spec.map (CommRingCat.ofHom (algebraMap k R)))

theorem actual_native_formal_closed_vertical_weighted_HOne_finite
    {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k)) [IsProper π]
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
    (sV : Finset ι) (nV : ι → ℕ)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) :
    let YR := pullback π gk
    let m₀ := originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase)
    let K := (∏ i ∈ sV, ((m₀ i).ker)^nV i).comap ρ
    let DR := (Scheme.Modules.pullback (pullback.fst π gk)).obj D₀
    let _ : YR.Over (Spec (CommRingCat.of R)) := ⟨pullback.snd π gk⟩
    HasNativeCofinalFrames DR ∧
      Module.Finite R Γ(nativePushPullLine K.subschemeι DR,⊤) ∧
      (Module.Finite R (Cohomology DR 1) → Module.Finite R (Cohomology (siteTensor DR K.sheaf) 1)) := by
  classical
  intro YR m₀ K DR overYR
  let _ : YR.Over (Spec (CommRingCat.of R)) := overYR
  let pY := pullback.fst π gk
  let rY := pullback.snd π gk
  let _ : Algebra R k := (PowerSeries.constantCoeff : R →+* k).toAlgebra
  let _ : Module.Finite R k := actual_native_formal_residue_finite k
  let _ : IsProper rY := inferInstanceAs (IsProper (pullback.snd π gk))
  let _ : LocallyOfFiniteType rY := inferInstanceAs (LocallyOfFiniteType rY)
  let _ : IsAffineHom gk := isAffineHom_of_isAffine gk
  let _ : IsAffineHom pY := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback π gk).flip (inferInstance : IsAffineHom gk)
  have hFrame : HasNativeCofinalFrames DR := pullback_hasNativeCofinalFrames pY D₀ hD₀
  obtain ⟨m,hm,hd,hRange,hK⟩ := actual_native_formal_closed_vertical_marked_roster
    k π p hbase A v avoid owns ρ hρY hρS Hρ sV nV
  let _ : ∀ i, IsClosedImmersion (m i) := fun i => (hm i).2.2.2.1
  let U (i : ι) : YR.affineOpens :=
    ⟨pY ⁻¹ᵁ (v i).opensRange,(isAffineOpen_opensRange (v i)).preimage pY⟩
  have hJet : Module.Finite R Γ(nativePushPullLine K.subschemeι DR,⊤) :=
    actual_finite_residue_affine_marked_sections_finite R k rY sV m
      (fun i => (hm i).2.2.1) U hRange nV K hK hd DR hFrame
  refine ⟨hFrame,hJet,?_⟩
  intro hOld
  obtain ⟨hz,hS⟩ := actual_native_closed_ideal_line_shortExact K DR hFrame
  let S := ShortComplex.mk (nativeIdealLineMultiplication K DR)
    (nativePushPullLineUnit K.subschemeι DR) hz
  let _ : Module.Finite R Γ(S.X₃,⊤) := hJet
  let _ : Module.Finite R (Cohomology S.X₃ 0) :=
    Module.Finite.equiv (cohomologyZeroBaseLinearEquiv R YR S.X₃).symm
  let _ : Module.Finite R (Cohomology S.X₂ 1) := hOld
  exact finite_cohomology_X₁ R YR hS 0 1 rfl

end
end BiranII.NativeFormalClosedVerticalWeightedHOneFinite
