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
namespace BiranII.NativeOriginalFormalGenericMarkedClass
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

theorem actual_native_original_formal_generic_marked_class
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
        let J := Jcenter t r M E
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
          let Xη := pullback pA iL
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
          IsPullback toY rT π gk ∧
          (∀ a, IsPullback (mη a) gη fη (qE a) ∧ mη a ≫ rT = 𝟙 _ ∧
            ∃ c : A a.1 →ₐ[k] Frac, mη a ≫ toY = Spec.map (CommRingCat.ofHom c.toRingHom) ≫ v a.1) ∧
          Iη = J.comap fη ∧
          ∃ (eη : Xη ≅ Iη.blowup)
            (hCartη : ∀ a, ((mη a).ker.comap Iη.blowupToBase).IsEffectiveCartier),
            eη.hom ≫ Iη.blowupToBase ≫ toY = jη ≫ fY ∧
            eη.hom ≫ Iη.blowupToBase ≫ rT = rη ∧
            (∀ a, (Hgen a).comap jη = ((mη a).ker.comap Iη.blowupToBase).comap eη.hom ∧
              LineBundleClass.pullback jη (mk (hH a).toInvertibleSheaf) =
                LineBundleClass.pullback eη.hom (mk (hCartη a).toInvertibleSheaf)) ∧
            (∀ i, LineBundleClass.pullback (jη ≫ qV) (mk (hV i).toInvertibleSheaf) = 1) ∧
            let _ : Fintype ι := Fintype.ofFinite ι
            let _ : Fintype (Σ i, Marks i) := Fintype.ofFinite (Σ i, Marks i)
            ∀ (D₀ : NativeRealPic Y) (nV : ι → ℝ) (nH : (Σ i, Marks i) → ℝ),
              let Drel : NativeRealPic G.obj := nativeRealPicPullback fY D₀ +
                (∑ a, nH a ⊗ₜ[ℤ] Additive.ofMul (mk (hH a).toInvertibleSheaf)) +
                ∑ i, nV i ⊗ₜ[ℤ] Additive.ofMul
                  (LineBundleClass.pullback qV (mk (hV i).toInvertibleSheaf))
              let Dη : NativeRealPic Iη.blowup := nativeRealPicPullback (Iη.blowupToBase ≫ toY) D₀ +
                ∑ a, nH a ⊗ₜ[ℤ] Additive.ofMul (mk (hCartη a).toInvertibleSheaf)
              nativeRealPicPullback jη Drel = nativeRealPicPullback eη.hom Dη := by
  classical
  intro X₀ pX X' pE V U W D qE hOwn hOther G J cX qV fY Vgen Hgen hV hH
    pG jA pA Xη jη rη gη T fη rT pZ toY marks mη Iη
  have hl' : l ≫ (E.ι ≫ mu t) = Spec.map (CommRingCat.ofHom qe) :=
    (Category.assoc _ _ _).symm.trans hl
  let _ : Flat l := actual_selected_formal_branch_flat k (E.ι ≫ mu t) l hl'
  let _ : Flat iL := (Flat.SpecMap_iff).mpr
    (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat (PowerSeries k) Frac))
  let _ : Flat gη := inferInstanceAs (Flat (iL ≫ l))
  let _ : ∀ a, IsClosedImmersion (marks a).section_ := fun a =>
    actual_original_first_physical_sigma_open_mark_closed
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E a
  have hRanges := actual_original_first_physical_sigma_good_open_mark_ranges
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E hGood
  have hSupp (a : Σ i, Marks i) : ((marks a).section_.ker.support : Set ↥X') =
      Set.range (qE a) := by
    change ((qE a).ker.support : Set ↥X') = _
    let _ : IsClosedImmersion (qE a) := inferInstanceAs (IsClosedImmersion (marks a).section_)
    rw [Scheme.Hom.support_ker,(qE a).isClosedEmbedding.isClosed_range.closure_eq]
  have hDisj : Pairwise fun a b => Disjoint ((marks a).section_.ker.support : Set ↥X')
      ((marks b).section_.ker.support : Set ↥X') := by
    intro a b hab
    rw [hSupp a,hSupp b]
    exact hRanges hab
  obtain ⟨eG,heG⟩ := actual_original_second_relative_native_blowup_iso
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
  have hF : IsPullback jη rη pG gη :=
    (IsPullback.of_hasPullback pA iL).paste_horiz (IsPullback.of_hasPullback pG l)
  obtain ⟨eη,hCartη,hηF,hηR,hMark,hK,hIη,hIdeal,hPic⟩ :=
    actual_native_glued_marked_generic_blowup pE G.toFirst gη marks hDisj J
      rfl eG heG jη rη hF hH
  obtain ⟨hYT,hRead⟩ := actual_original_selected_formal_generic_marked_affine_readback
    π p hbase A v hv I hI avoid owns t r M E l hl
  have hQ : jη ≫ qV = eη.hom ≫ Iη.blowupToBase ≫ pZ := by
    calc
      _ = (jη ≫ G.toFirst) ≫ cX := (Category.assoc _ _ _).symm
      _ = (eη.hom ≫ Iη.blowupToBase ≫ fη) ≫ cX :=
        congrArg (fun u : Xη ⟶ X' => u ≫ cX) hηF.symm
      _ = _ := by simp only [pZ,cX,Category.assoc]
  have hBase : eη.hom ≫ Iη.blowupToBase ≫ toY = jη ≫ fY := by
    calc
      _ = (eη.hom ≫ Iη.blowupToBase ≫ pZ) ≫
        (proj₁ ≫ pullback.fst π (originalParameterProjection k)) := by
          simp only [toY,Category.assoc]
      _ = (jη ≫ qV) ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k)) :=
        congrArg (fun u : Xη ⟶ Zb => u ≫
          (proj₁ ≫ pullback.fst π (originalParameterProjection k))) hQ.symm
      _ = _ := Category.assoc _ _ _
  obtain ⟨_eT,_hL,_hY,hPar⟩ := actual_original_first_selected_formal_generic_iso
    (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv)
    (I := I) (hI := hI) (avoid := avoid) (owns := owns) t E l hl
  have hParam : (jη ≫ qV) ≫ Pu = rη ≫ formalFractionParameter k := by
    calc
      _ = (eη.hom ≫ Iη.blowupToBase ≫ pZ) ≫ Pu := congrArg (fun u => u ≫ Pu) hQ
      _ = eη.hom ≫ Iη.blowupToBase ≫ (pZ ≫ Pu) := by simp only [Category.assoc]
      _ = eη.hom ≫ Iη.blowupToBase ≫ (rT ≫ formalFractionParameter k) :=
        congrArg (fun u => eη.hom ≫ Iη.blowupToBase ≫ u) hPar
      _ = (eη.hom ≫ Iη.blowupToBase ≫ rT) ≫ formalFractionParameter k :=
        by simp only [Category.assoc]
      _ = _ := congrArg (fun u => u ≫ formalFractionParameter k) hηR
  have hVert (i : ι) : LineBundleClass.pullback (jη ≫ qV) (mk (hV i).toInvertibleSheaf) = 1 :=
    (actual_native_original_formal_generic_vertical_pic
      (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv)
      (I := I) (hI := hI) (avoid := avoid) (owns := owns) (jη ≫ qV) rη hParam hV i).2
  refine ⟨hYT,?_,hIη,eη,hCartη,hBase,hηR,fun a => ⟨hIdeal a,hPic a⟩,hVert,?_⟩
  · intro a
    have hM : mη a ≫ rT = 𝟙 _ := ((marks a).pullback gη).id
    exact ⟨hMark a,hM,hRead a (mη a) (hMark a) hM⟩
  intro ftI ftS D₀ nV nH Drel Dη
  let _ : Fintype ι := ftI
  let _ : Fintype (Σ i, Marks i) := ftS
  have hVzero (i : ι) :
      LineBundleClass.pullback jη (LineBundleClass.pullback qV (mk (hV i).toInvertibleSheaf)) = 1 :=
    (LineBundleClass.pullback_comp jη qV (mk (hV i).toInvertibleSheaf)).trans (hVert i)
  have h := (actual_native_real_outer_class_restriction jη eη fY (Iη.blowupToBase ≫ toY)
    (fun a => mk (hH a).toInvertibleSheaf) (fun a => mk (hCartη a).toInvertibleSheaf)
    (fun i => LineBundleClass.pullback qV (mk (hV i).toInvertibleSheaf))
    hBase hPic hVzero D₀ nH nV).1
  change nativeRealPicPullback jη (nativeRealPicPullback fY D₀ +
    (∑ a, nH a ⊗ₜ[ℤ] Additive.ofMul (mk (hH a).toInvertibleSheaf)) +
    ∑ i, nV i ⊗ₜ[ℤ] Additive.ofMul
      (LineBundleClass.pullback qV (mk (hV i).toInvertibleSheaf))) = _
  rw [add_right_comm]
  exact h

end
end BiranII.NativeOriginalFormalGenericMarkedClass
