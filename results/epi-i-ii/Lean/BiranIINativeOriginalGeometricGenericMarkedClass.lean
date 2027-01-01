import BiranIINativeOriginalFormalGenericMarkedClass
import BiranIINativeGeometricGenericMarkedClassExtension
import BiranIINativeOriginalFormalGenericVerticalPic
import BiranIINativeGluedMarkedGenericBlowup
import BiranIINativeRealPicardCurveReadback
import BiranIIOriginalSelectedFormalGenericMarkedAffineReadback
import BiranIIOriginalSelectedFormalBranchFlat
import BiranIIOriginalSecondRelativeReesOfficialBlowup
import BiranIIOriginalSecondFormalProjective
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.BaseChange
import BiranIIOriginalPrincipalRatioGraph
import BiranIIOriginalFirstCenterRelativeGlued

/-! The exact original selected formal second family is proper and
its actual generic scalar extensions are projective. Reuse the
native A formal projectivity theorem on the same G, selected affine
E, actual marked graph ideals with translated quadratic axes, and
the same formal lift l. No new blowup comparison or generic marking
construction. -/
namespace BiranII.NativeOriginalGeometricGenericMarkedClass
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
open BiranII.OriginalGluedSelectedZeroFiberMark
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u w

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

local notation "m" => (originalFirstPhysicalSigmaRosterRelative (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI)
  (avoid := avoid) (owns := owns))
local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))



local notation "good" => (originalFirstPhysicalSigmaRosterGoodOpen (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalPrincipalRatioGraph
open BiranII.OriginalFirstPhysicalSecondOwnMarkSplit

open BiranII.OriginalFirstPhysicalSecondAffineRees

open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open BiranII.OriginalAbsoluteFirstCenterOffSupportProj
open reesAlgebra

local notation "Jcenter" => (originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := π)
  (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalSecondOwnAffineReesOffCenterIso BiranII.OpenChartOffSupportSeam

open BiranII.OriginalSecondOwnAffineOffCenterCartesian
open BiranII.OriginalSecondRelativeGlueBase
open BiranII.SecondRelativeReesFixedDiagram

open BiranII.OriginalSecondRelativeReesPhysicalCharts
open BiranII.SecondRelativeReesFixedGluing
open BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalSecondRelativeReesBlowup
open EPI.ActualNativeMarkedReesOfficialBlowupIso


open BiranII.OriginalFirstRelativeProjective
open BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalSecondRelativeReesOfficialBlowup
open BiranII.OriginalSecondRelativeReesProper
local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalSecondFormalProjective

open BiranII.NativeGluedMarkedGenericBlowup BiranII.NativeOriginalFormalGenericVerticalPic
open BiranII.NativeRealPicardCurveReadback BiranII.OriginalSelectedFormalGenericMarkedAffineReadback
open BiranII.OriginalFirstSelectedFormalGenericIso BiranII.OriginalFormalFractionParameter
open BiranII.OriginalSelectedFormalBranchFlat
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
local notation "Frac" => (FractionRing (PowerSeries k))
local notation "iL" => (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) Frac)))
local notation "gk" => (Spec.map (CommRingCat.ofHom (algebraMap k Frac)))
local notation "qe" => (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PowerSeries k) PowerSeries.X)
local notation "proj₁" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.NativeOriginalFormalGenericMarkedClass BiranII.NativeGeometricGenericMarkedClassExtension

theorem actual_native_original_geometric_generic_marked_class
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (hGood : E ≤ good t r M h0)
    (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
    [Etale (E.ι ≫ mu t)]
    (hl : (l ≫ E.ι) ≫ mu t = Spec.map (CommRingCat.ofHom qe)) :
    let _X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX := pullback.snd Pu (mu t)
    let X' := pullback pX E.ι
    let pE := pullback.snd pX E.ι
    ∀ V : (Σ i, Marks i) → X'.affineOpens,
      let U : (Σ i, Marks i) → X'.Opens := fun a => (V a).val
      let W : X'.Opens := originalSecondRelativeOffOpen
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E
      let D : ReesChartData U W := originalSecondRelativePhysicalReesChartData
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E V
      let qE : (Σ i, Marks i) → (E.toScheme ⟶ X') := q t r M E
      ∀ (hOwn : ∀ a, (⊤ : E.toScheme.Opens) ≤ (qE a) ⁻¹ᵁ (V a).val)
        (hOther : ∀ a b, b ≠ a → Disjoint ((V a).val : Set ↥X') (Set.range (qE b))),
        let G : GluedSecondRees D := originalSecondRelativeReesBlowup
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
        let _J := Jcenter t r M E
        let cX : X' ⟶ Zb := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
        let qV : G.obj ⟶ Zb := G.toFirst ≫ cX
        let fY : G.obj ⟶ Y := qV ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k))
        let Vgen (i : ι) : (Zb).IdealSheafData :=
          ((BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark
            (π := π) (p := p) (hbase := hbase) i).ker).comap proj₁
        let Hgen (a : Σ i, Marks i) : G.obj.IdealSheafData := (qE a).ker.comap G.toFirst
        ∀ (hV : ∀ i, (Vgen i).IsEffectiveCartier) (hH : ∀ a, (Hgen a).IsEffectiveCartier),
          let pG := G.toFirst ≫ pE
          let jA := pullback.fst pG l
          let pA := pullback.snd pG l
          let _Xη := pullback pA iL
          let jη := pullback.fst pA iL ≫ jA
          let rη := pullback.snd pA iL
          let gη := iL ≫ l
          let T := pullback pE gη
          let fη := pullback.fst pE gη
          let rT := pullback.snd pE gη
          let pZ : T ⟶ Zb := (fη ≫ pullback.fst pX E.ι) ≫ pullback.fst Pu (mu t)
          let toY := pZ ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k))
          let marks : (Σ i, Marks i) → SplitEpi pE := fun a =>
            ⟨qE a,(actual_original_first_physical_sigma_open_mark_projections
              (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
              (hI := hI) (avoid := avoid) (owns := owns) t r M E a).2⟩
          let mη : (Σ i, Marks i) → (Spec (CommRingCat.of Frac) ⟶ T) :=
            fun a => ((marks a).pullback gη).section_
          let Iη : T.IdealSheafData := ⨅ a, (mη a).ker
          ∀ (K : Type u) [Field K] [Algebra Frac K] [Algebra k K] [IsScalarTower k Frac K],
            let aK := Spec.map (CommRingCat.ofHom (algebraMap Frac K))
            let XK := pullback rη aK
            let jK := pullback.fst rη aK ≫ jη
            let rK := pullback.snd rη aK
            let TK := pullback rT aK
            let fK := pullback.fst rT aK
            let pTK := pullback.snd rT aK
            let marksη : (Σ i, Marks i) → SplitEpi rT := fun a => (marks a).pullback gη
            let mK : (Σ i, Marks i) → (Spec (CommRingCat.of K) ⟶ TK) :=
              fun a => ((marksη a).pullback aK).section_
            let IK : TK.IdealSheafData := ⨅ a, (mK a).ker
            IsPullback (fK ≫ toY) pTK π (Spec.map (CommRingCat.ofHom (algebraMap k K))) ∧
            (∀ a, mK a ≫ pTK = 𝟙 _ ∧ mK a ≫ fK = aK ≫ mη a ∧
              (mK a).ker = (mη a).ker.comap fK ∧
              ∃ c : A a.1 →ₐ[k] Frac,
                mη a ≫ toY = Spec.map (CommRingCat.ofHom c.toRingHom) ≫ v a.1 ∧
                mK a ≫ fK ≫ toY =
                  Spec.map (CommRingCat.ofHom ((IsScalarTower.toAlgHom k Frac K).comp c).toRingHom) ≫ v a.1) ∧
            IK = Iη.comap fK ∧
            Pairwise (fun a b : Σ i, Marks i => Disjoint ((mK a).ker.support : Set ↥TK)
              ((mK b).ker.support : Set ↥TK)) ∧
            ∃ (eK : XK ≅ IK.blowup)
              (hCartK : ∀ a, ((mK a).ker.comap IK.blowupToBase).IsEffectiveCartier),
              eK.hom ≫ IK.blowupToBase ≫ pTK = rK ∧
              eK.hom ≫ IK.blowupToBase ≫ fK ≫ toY = jK ≫ fY ∧
              (∀ a, LineBundleClass.pullback jK (mk (hH a).toInvertibleSheaf) =
                LineBundleClass.pullback eK.hom (mk (hCartK a).toInvertibleSheaf)) ∧
              (∀ i, LineBundleClass.pullback jK
                (LineBundleClass.pullback qV (mk (hV i).toInvertibleSheaf)) = 1) ∧
              let _ : Fintype ι := Fintype.ofFinite ι
              let _ : Fintype (Σ i, Marks i) := Fintype.ofFinite (Σ i, Marks i)
              ∀ (D₀ : NativeRealPic Y) (nV : ι → ℝ) (nH : (Σ i, Marks i) → ℝ),
                let Drel : NativeRealPic G.obj := nativeRealPicPullback fY D₀ +
                  (∑ a, nH a ⊗ₜ[ℤ] Additive.ofMul (mk (hH a).toInvertibleSheaf)) +
                  ∑ i, nV i ⊗ₜ[ℤ] Additive.ofMul
                    (LineBundleClass.pullback qV (mk (hV i).toInvertibleSheaf))
                let DK : NativeRealPic IK.blowup :=
                  nativeRealPicPullback (IK.blowupToBase ≫ fK ≫ toY) D₀ +
                    ∑ a, nH a ⊗ₜ[ℤ] Additive.ofMul (mk (hCartK a).toInvertibleSheaf)
                nativeRealPicPullback jK Drel = nativeRealPicPullback eK.hom DK := by
  classical
  intro X₀ pX X' pE V U W D qE hOwn hOther G J cX qV fY Vgen Hgen hV hH
    pG jA pA Xη jη rη gη T fη rT pZ toY marks mη Iη K _ _ _ _ aK XK jK rK TK fK pTK marksη mK IK
  obtain ⟨hYT,hMarks,_hIη,eη,hCartη,hBase,hGround,hHη,hVert,_hClass⟩ :=
    actual_native_original_formal_generic_marked_class
      (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E hGood l hl V hOwn hOther hV hH
  let hClosed (a : Σ i, Marks i) : IsClosedImmersion (qE a) :=
    actual_original_first_physical_sigma_open_mark_closed
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E a
  let _ : ∀ a, IsClosedImmersion (qE a) := hClosed
  let _ : ∀ a, IsClosedImmersion (marksη a).section_ := fun a =>
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (hMarks a).1.flip (hClosed a)
  have hRanges := actual_original_first_physical_sigma_good_open_mark_ranges
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E hGood
  have hSupp (a : Σ i, Marks i) : (((mη a).ker).support : Set ↥T) =
      fη ⁻¹' Set.range (qE a) := by
    have hK : (mη a).ker = (qE a).ker.comap fη :=
      Scheme.IdealSheafData.ker_eq_comap_of_isPullback (qE a) (hMarks a).1
    let _ : IsClosedImmersion (qE a) := hClosed a
    rw [hK,Scheme.IdealSheafData.support_comap,TopologicalSpace.Closeds.coe_preimage,
      Scheme.Hom.support_ker,(qE a).isClosedEmbedding.isClosed_range.closure_eq]
  have hDisj : Pairwise fun a b =>
      Disjoint ((marksη a).section_.ker.support : Set ↥T) ((marksη b).section_.ker.support : Set ↥T) := by
    intro a b hab
    change Disjoint ((mη a).ker.support : Set ↥T) ((mη b).ker.support : Set ↥T)
    rw [hSupp a,hSupp b]
    exact Set.disjoint_left.mpr (fun x hx hy => Set.disjoint_left.mp (hRanges hab) hx hy)
  have hVη (i : ι) :
      LineBundleClass.pullback jη (LineBundleClass.pullback qV (mk (hV i).toInvertibleSheaf)) = 1 :=
    (LineBundleClass.pullback_comp _ _ _).trans (hVert i)
  obtain ⟨eK,hCartK,hKG,hKB,hMk,hIK,hVK,hClassK⟩ :=
    actual_native_geometric_generic_marked_class_extension Frac K rT rη toY jη fY marksη
      hDisj eη hCartη hGround hBase (fun a => mk (hH a).toInvertibleSheaf)
      (fun i => LineBundleClass.pullback qV (mk (hV i).toInvertibleSheaf))
      (fun a => (hHη a).2) hVη
  have hKGround : aK ≫ gk = Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
    calc
      _ = Spec.map (CommRingCat.ofHom ((algebraMap Frac K).comp (algebraMap k Frac))) :=
        (Spec.map_comp (CommRingCat.ofHom (algebraMap k Frac))
          (CommRingCat.ofHom (algebraMap Frac K))).symm
      _ = _ := congrArg (fun g : k →+* K => Spec.map (CommRingCat.ofHom g))
        (IsScalarTower.algebraMap_eq k Frac K).symm
  have hYPB : IsPullback (fK ≫ toY) pTK π (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
    rw [← hKGround]
    exact (IsPullback.of_hasPullback rT aK).paste_horiz hYT
  have hDisjK : Pairwise (fun a b : Σ i, Marks i => Disjoint ((mK a).ker.support : Set ↥TK)
      ((mK b).ker.support : Set ↥TK)) := by
    intro a b hab
    rw [(hMk a).2.2.1,(hMk b).2.2.1,Scheme.IdealSheafData.support_comap,
      Scheme.IdealSheafData.support_comap]
    exact Set.disjoint_left.mpr (fun x hx hy => Set.disjoint_left.mp (hDisj hab) hx hy)
  refine ⟨hYPB,?_,hIK,hDisjK,eK,hCartK,hKG,hKB,fun a => (hMk a).2.2.2,hVK,hClassK⟩
  intro a
  obtain ⟨_hc,_hc',c,hcRead⟩ := hMarks a
  obtain ⟨hkGround,hkM,hkKer,_hkPic⟩ := hMk a
  refine ⟨hkGround,hkM,hkKer,c,hcRead,?_⟩
  calc
    _ = (mK a ≫ fK) ≫ toY := (Category.assoc _ _ _).symm
    _ = (aK ≫ mη a) ≫ toY := congrArg (fun u => u ≫ toY) hkM
    _ = aK ≫ (mη a ≫ toY) := Category.assoc _ _ _
    _ = aK ≫ (Spec.map (CommRingCat.ofHom c.toRingHom) ≫ v a.1) :=
      congrArg (fun u => aK ≫ u) hcRead
    _ = (aK ≫ Spec.map (CommRingCat.ofHom c.toRingHom)) ≫ v a.1 :=
      (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun u => u ≫ v a.1)
      ((Spec.map_comp (CommRingCat.ofHom c.toRingHom) (CommRingCat.ofHom (algebraMap Frac K))).symm)

end
end BiranII.NativeOriginalGeometricGenericMarkedClass
