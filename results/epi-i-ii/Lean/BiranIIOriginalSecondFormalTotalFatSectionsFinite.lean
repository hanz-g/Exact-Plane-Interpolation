import BiranIIOriginalSecondBaseChangedWeightedMarkRoster
import BiranIIOriginalSelectedFormalBranchFlat
import BiranIIOriginalFirstWeightedVerticalGlobalAtlas
import BiranIINativeFlatPulledAffineChart
import BiranIINativeLocalMarkedFatLineFinite
import BiranIINativeTotalWeightedLineRetainVertical
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! Actual finite thick-mark target on the original complete-DVR first total.
The same selected l, qE, pulled V, horizontal ideal K and retained
vertical line Q as the original total H¹ comparison. Finiteness comes
from the genuine split coefficient quotient, not field rank. -/
namespace BiranII.OriginalSecondFormalTotalFatSectionsFinite
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
open BiranII.OriginalGluedSelectedZeroFiberMark
open BiranII.OriginalSecondBaseChangedWeightedMarkRoster
open BiranII.OriginalFirstWeightedVerticalGlobalAtlas BiranII.NativeFlatPulledAffineChart
open BiranII.NativeLocalMarkedFatLineFinite BiranII.NativeClosedLineDiagram
open EPI.ActualNativeFrameTransport EPI.ActualNativeRegularIdealPullback EPI.ActualOpenDualFrame
open EPI.ActualSiteTensorSection BiranII.NativeCofinalSiteTensorFrame
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
/-- The actual affine coefficient algebra of a marked chart is induced
by its own structural arrow, and the retained section supplies a
split ring map. No chart or marked point is chosen independently. -/
private theorem actual_local_affine_marked_sections_finite
    (L : Type u) [CommRing L] [IsLocalRing L] {T : Scheme.{u}}
    (rT : T ⟶ Spec (CommRingCat.of L)) [LocallyOfFiniteType rT]
    {ν : Type w} (s : Finset ν) (m : ν → (Spec (CommRingCat.of L) ⟶ T))
    [∀ a, IsClosedImmersion (m a)]
    (hm : ∀ a, m a ≫ rT = 𝟙 _)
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
  let B (a : ν) : Type u := Γ(T,(U a).val)
  let _ : ∀ a, CommRing (B a) := fun a => inferInstanceAs (CommRing Γ(T,(U a).val))
  let v (a : ν) : Spec (CommRingCat.of (B a)) ⟶ T := (U a).property.fromSpec
  let _ : ∀ a, IsOpenImmersion (v a) := fun a =>
    IsAffineOpen.isOpenImmersion_fromSpec (U a).property
  let b (a : ν) : CommRingCat.of L ⟶ CommRingCat.of (B a) :=
    Spec.preimage (v a ≫ rT)
  let _ : ∀ a, Algebra L (B a) := fun a => (b a).hom.toAlgebra
  have hv (a : ν) : v a ≫ rT = Spec.map (CommRingCat.ofHom (algebraMap L (B a))) := by
    change v a ≫ rT = Spec.map (b a)
    exact (Spec.map_preimage _).symm
  let _ : ∀ a, Algebra.FiniteType L (B a) := fun a => by
    have hFt : LocallyOfFiniteType (v a ≫ rT) := inferInstance
    rw [hv a] at hFt
    exact RingHom.finiteType_algebraMap.1
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 hFt)
  have hp (a : ν) : Set.range (m a) ⊆ Set.range (v a) := by
    change Set.range (m a) ⊆ Set.range (U a).property.fromSpec
    rw [(U a).property.range_fromSpec]
    exact hRange a
  let z (a : ν) : CommRingCat.of (B a) ⟶ CommRingCat.of L :=
    Spec.preimage (IsOpenImmersion.lift (v a) (m a) (hp a))
  have hz (a : ν) : Spec.map (z a) ≫ v a = m a :=
    (congrArg (fun f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of (B a)) =>
      f ≫ v a) (Spec.map_preimage (IsOpenImmersion.lift (v a) (m a) (hp a)))).trans
      (IsOpenImmersion.lift_fac (v a) (m a) (hp a))
  have hb (a : ν) : b a ≫ z a = 𝟙 (CommRingCat.of L) := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_id]
    have hv' : v a ≫ rT = Spec.map (b a) := hv a
    rw [← hv',← Category.assoc,hz,hm]
  let r (a : ν) : B a →ₐ[L] L := by
    let zRing : B a →+* L := (z a).hom
    have hRing : zRing.comp (algebraMap L (B a)) = RingHom.id L :=
      (CommRingCat.hom_comp (b a) (z a)).symm.trans
        ((congrArg (fun f : CommRingCat.of L ⟶ CommRingCat.of L => f.hom) (hb a)).trans
          CommRingCat.hom_id)
    refine { zRing with commutes' := ?_ }
    intro x
    change zRing.toFun ((algebraMap L (B a)).toFun x) = algebraMap L L x
    exact (congrArg (fun f : L →+* L => f.toFun x) hRing).trans (Algebra.algebraMap_self_apply x).symm
  have hmark (a : ν) : Spec.map (CommRingCat.ofHom (r a).toRingHom) ≫ v a = m a := by
    change Spec.map (z a) ≫ v a = m a
    exact hz a
  exact actual_native_local_marked_weighted_line_sections_finite L s m B v hv r hmark hd weight K hK Q hQ

def FormalTotalSelectedFatTarget
    (L : Type u) [CommRing L] {E X T : Scheme.{u}} {ν : Type w}
    (g : Spec (CommRingCat.of L) ⟶ E) (f : T ⟶ X)
    (rT : T ⟶ Spec (CommRingCat.of L)) (qE : ν → (E ⟶ X))
    (s : Finset ν) (weight : ν → ℕ) (K : T.IdealSheafData)
    (Q : T.Modules) : Prop :=
  let _ : T.Over (Spec (CommRingCat.of L)) := ⟨rT⟩
  HasNativeCofinalFrames Q ∧
  ∃ mSel : ν → (Spec (CommRingCat.of L) ⟶ T),
    (∀ a, IsPullback (mSel a) g f (qE a) ∧
      mSel a ≫ rT = 𝟙 (Spec (CommRingCat.of L)) ∧
      IsClosedImmersion (mSel a) ∧ (mSel a).ker = (qE a).ker.comap f) ∧
    Pairwise (fun a b => Disjoint (((mSel a).ker).support : Set ↥T)
      (((mSel b).ker).support : Set ↥T)) ∧
    K = (∏ a ∈ s, (mSel a).ker ^ weight a) ∧
    Module.Finite L Γ(nativePushPullLine K.subschemeι Q,⊤)

variable {k R : Type u} [Field k] [CommRing R] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

variable (hI : I = ⨅ i, (BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (owns := owns))


universe w'
variable {Marks : ι → Type w'}

private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))



open BiranII.OriginalFirstCenterRelativeGlued BiranII.OriginalSelectedFormalBranchFlat
local notation "qe" => (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PowerSeries k) PowerSeries.X)
local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj₁" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "oldMark" i:arg => (BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark
  (π := π) (p := p) (hbase := hbase) i)

theorem actual_original_second_formal_total_marked_fat_sections_finite
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (hProper : IsProper Pu)
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = BiranII.OriginalPointedCoordinateGraph.parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
    [Etale (E.ι ≫ mu t)] (hl : (l ≫ E.ι) ≫ mu t = Spec.map (CommRingCat.ofHom qe))
    (s : Finset (Σ i, Marks i)) (weight : (Σ i, Marks i) → ℕ)
    (sV : Finset ι) (nV : ι → ℕ)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) :
    let _X₀ := pullback Pu (mu t)
    let pX := pullback.snd Pu (mu t)
    let X' := pullback pX E.ι
    let pE := pullback.snd pX E.ι
    let g := l
    let T := pullback pE g
    let f := pullback.fst pE g
    let rT := pullback.snd pE g
    let qE : (Σ i, Marks i) → (E.toScheme ⟶ X') := q t r M E
    let K := (∏ a ∈ s, (qE a).ker ^ weight a).comap f
    let JV : (Zb).IdealSheafData := ∏ i ∈ sV, (((oldMark i).ker).comap proj₁) ^ nV i
    let pZ : T ⟶ Zb := (f ≫ pullback.fst pX E.ι) ≫ pullback.fst Pu (mu t)
    let toY : T ⟶ Y := pZ ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k))
    let Q := siteTensor ((Scheme.Modules.pullback toY).obj D₀) ((Scheme.Modules.pullback pZ).obj JV.sheaf)
    ∀ (V : (Σ i, Marks i) → X'.affineOpens)
      (_hOwn : ∀ a, (⊤ : E.toScheme.Opens) ≤ (qE a) ⁻¹ᵁ (V a).val)
      (_hOther : ∀ a b, b ≠ a → Disjoint ((V a).val : Set ↥X') (Set.range (qE b))),
      FormalTotalSelectedFatTarget (PowerSeries k) g f rT qE s weight K Q := by
  classical
  intro X₀ pX X' pE g T f rT qE K JV pZ toY Q V hOwn hOther
  let _ : IsProper Pu := hProper
  let _ : IsProper pX := inferInstanceAs (IsProper (pullback.snd Pu (mu t)))
  let _ : IsProper pE := inferInstanceAs (IsProper (pullback.snd pX E.ι))
  let _ : IsProper rT := inferInstanceAs (IsProper (pullback.snd pE g))
  let _ : LocallyOfFiniteType rT := inferInstanceAs (LocallyOfFiniteType rT)
  have hl' : l ≫ (E.ι ≫ mu t) = Spec.map (CommRingCat.ofHom qe) :=
    (Category.assoc _ _ _).symm.trans hl
  let _ : Flat l := actual_selected_formal_branch_flat k (E.ι ≫ mu t) l hl'
  let _ : Flat g := inferInstanceAs (Flat l)
  let _ : IsAffineHom g := isAffineHom_of_isAffine g
  let _ : Flat f := inferInstanceAs (Flat (pullback.fst pE g))
  let _ : IsAffineHom f :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback pE g).flip
      (inferInstance : IsAffineHom g)
  have hV : RegularPrincipalAroundEveryPoint JV :=
    actual_original_first_weighted_vertical_global_atlas
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) sV nV
  have hD : HasNativeCofinalFrames ((Scheme.Modules.pullback toY).obj D₀) :=
    pullback_hasNativeCofinalFrames toY D₀ hD₀
  have hJV : HasNativeCofinalFrames ((Scheme.Modules.pullback pZ).obj JV.sheaf) :=
    pullback_hasNativeCofinalFrames pZ JV.sheaf (ideal_hasNativeCofinalFrames JV hV)
  have hQ : HasNativeCofinalFrames Q :=
    actual_site_tensor_has_native_cofinal_frames _ _ hD hJV
  obtain ⟨mSel,hm,hd,hK⟩ := actual_original_second_base_changed_weighted_mark_roster
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E g s weight V hOwn hOther
  let hClosed : ∀ a, IsClosedImmersion (mSel a) := fun a => (hm a).2.2.1
  let _ : ∀ a, IsClosedImmersion (mSel a) := hClosed
  let Pulled (a : Σ i, Marks i) := nativeFlatPulledAffineChart f (V a)
  let U (a : Σ i, Marks i) : T.affineOpens := (Pulled a).V
  have hRange (a : Σ i, Marks i) : Set.range (mSel a) ⊆ ((U a).val : Set ↥T) := by
    rintro _ ⟨x,rfl⟩
    have hU : (U a).val = f ⁻¹ᵁ (V a).val := (Pulled a).preimage_eq
    rw [hU]
    apply (Scheme.Hom.mem_preimage f).mpr
    have hmem := (Scheme.Hom.mem_preimage (qE a)).mp
      (hOwn a (TopologicalSpace.Opens.mem_top (g x)))
    have he : f (mSel a x) = qE a (g x) :=
      (Scheme.Hom.comp_apply (mSel a) f x).symm.trans
        ((congrArg (fun u : Spec (CommRingCat.of (PowerSeries k)) ⟶ X' => u x)
          (hm a).1.w).trans (Scheme.Hom.comp_apply g (qE a) x))
    change f (mSel a x) ∈ (V a).val
    rw [he]
    exact hmem
  have hFinite :=
    actual_local_affine_marked_sections_finite (PowerSeries k) rT s mSel
      (fun a => (hm a).2.1) U hRange weight K hK hd Q hQ
  exact ⟨hQ,mSel,hm,hd,hK,hFinite⟩

end
end BiranII.OriginalSecondFormalTotalFatSectionsFinite
