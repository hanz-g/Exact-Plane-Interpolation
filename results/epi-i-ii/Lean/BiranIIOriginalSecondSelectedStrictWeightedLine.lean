import BiranIIOriginalSecondSelectedStrictHorizontalUnit
import BiranIIOriginalSecondSelectedStrictSurfacePrebase
import BiranIINativeStrictSurfaceLineFactors
import BiranIIOriginalSecondSelectedCentralNativeLineSections
import BiranIIOriginalFirstWeightedVerticalGlobalAtlas
import BiranIIOriginalSecondHorizontalRegularAtlas
import BiranIISecondNativeWholeLineCofinalFrames
/-! Actual original §2.1 and degree zero of §3 over the selected field k.
This is the same D₀ / horizontal / vertical tensor L pulled to the exact
selected K→k fiber; no other component of Spec K enters the equalizer. -/
namespace BiranII.OriginalSecondSelectedStrictWeightedLine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
open BiranII.OriginalGluedSelectedZeroFiberMark
open scoped AlgebraicGeometry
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

local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))




open BiranII.OriginalPrincipalRatioGraph
open BiranII.OriginalFirstPhysicalSecondOwnMarkSplit

open BiranII.OriginalFirstPhysicalSecondAffineRees

open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open BiranII.OriginalAbsoluteFirstCenterOffSupportProj
open reesAlgebra


open BiranII.OriginalSecondOwnAffineReesOffCenterIso BiranII.OpenChartOffSupportSeam

open BiranII.OriginalSecondOwnAffineOffCenterCartesian
open BiranII.OriginalSecondRelativeGlueBase
open BiranII.SecondRelativeReesFixedDiagram

open BiranII.OriginalSecondRelativeReesPhysicalCharts
open BiranII.SecondRelativeReesFixedGluing
open BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalPointedCoordinateGraph

open BiranII.OriginalSecondRelativeReesBlowup
open BiranII.OriginalSecondCenterPhysicalParameterZeroMarks

open BiranII.OriginalSecondRelativeReesPhysicalCut
open BiranII.OriginalSecondOwnAffineParameterZeroChart
open BiranII.OriginalSecondOwnAffineReesParameterCutGraded
open BiranII.OriginalSecondOwnAffineReesParameterCutProjCartesian
open BiranII.SecondReesPhysicalCutCoverCore
open BiranII.OriginalSecondRelativeReesPhysicalCutMarkedChart
open BiranII.OriginalSecondRelativeReesPhysicalCutOffChart
open BiranII.OriginalSecondCenterPhysicalParameterZeroCover

open BiranII.OriginalFirstPrebaseStrictSurfaceImage BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalSurfaceAffineLabel
open BiranII.SecondCutSchematicUnionOpenTest BiranII.SecondCutMarkedVerticalIdealZero
open BiranII.OriginalFirstPhysicalFiniteUnionAmbientReadback

local notation "Zb" => (BiranII.OriginalFirstCenterRelativeGlued.originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "za" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu za)
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalSecondPhysicalSchematicCentralUnion BiranII.OriginalSecondPhysicalCentralVerticalDisjoint
open BiranII.NativeFiniteSchematicUnionLineSections BiranII.NativeClosedLineDiagram
open EPI.ActualOpenDualFrame Opposite

open BiranII.OriginalSecondPhysicalSelectedSchematicCentralUnion

open BiranII.OriginalSecondSelectedCentralNativeLineSections
open BiranII.OriginalFirstWeightedVerticalGlobalAtlas BiranII.OriginalSecondHorizontalRegularAtlas
open BiranII.SecondNativeWholeLineCofinalFrames
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeFrameTransport
open scoped BigOperators

local notation "proj₁" => (BiranII.OriginalFirstCenterRelativeGlued.originalFirstGluedToProduct
  (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.NativeStrictSurfaceLineFactors BiranII.OriginalSecondPhysicalHorizontalWeightedTrace
open BiranII.NativeCofinalSiteTensorFrame EPI.ActualSiteTensorSection

open AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativeFrameTransport
open BiranII.OriginalSecondSelectedStrictHorizontalUnit BiranII.OriginalSecondSelectedStrictSurfacePrebase
open BiranII.OriginalFirstPrebaseSurfaceZeroSection

/-! Actual selected strict component, actual central weighted line,
and the genuine original prebase strict surface. Only the horizontal
factor trivializes; the same old vertical weighted line and D0
are pulled through the actual comparison over the same residue field. -/
theorem actual_original_second_selected_strict_weighted_line
    [Finite (Σ i, Marks i)] [IsSeparated π] (hProper : IsProper Pu)
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    [DecidableEq (Σ i, Marks i)]
    (sH : Finset (Σ i, Marks i)) (nH : (Σ i, Marks i) → ℕ)
    (dir : (Σ i, Marks i) → Fin 2 → k)
    (sV : Finset ι) (nV : ι → ℕ)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let X' : Scheme.{u} := pullback pX E.ι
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
      let pE : X' ⟶ E.toScheme := pullback.snd pX E.ι
      let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
      let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
      let JC : Ideal C := Ideal.span ({uE t} : Set C)
      let K : CommRingCat.{u} := CommRingCat.of (C ⧸ JC)
      let jC : C ⟶ K :=
        ConcreteCategory.ofHom (C := CommRingCat) (X := C) (Y := K) (Ideal.Quotient.mk JC)
      let sZero : Spec K ⟶ E.toScheme := Spec.map jC ≫ E.toScheme.isoSpec.inv
      let F : Scheme.{u} := pullback pE sZero
      let fCut : F ⟶ X' := pullback.fst pE sZero
      let L : SecondPhysicalCut G.toFirst fCut := originalSecondRelativeReesPhysicalCut
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
      let B : (Σ i, Marks i) → CommRingCat.{u} := fun a => Γ(X', U a)
      let _cV : ∀ a, C ⟶ B a := fun a => originalSecondOwnAffineBaseCoeff (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t E (V a)
      let J2 : ∀ a, Ideal (B a) := fun a => originalFirstPhysicalSecondAffineIdeal
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E (V a)
      let c : X' ⟶ Zb := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
      let axis (a : Σ i, Marks i) (j : Fin 2) : C := uE (algebraMap k R (dir a j))
      ∀ (_hGraph : ∀ a, ∃ φ : MvPolynomial (Fin 2) C →+* B a,
          J2 a = (RingHom.ker (MvPolynomial.eval (axis a))).map φ),
      let JV : (Zb).IdealSheafData := ∏ i ∈ sV,
        ((BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark
          (π := π) (p := p) (hbase := hbase) i).ker.comap proj₁) ^ nV i
      let JH : G.obj.IdealSheafData := ∏ a ∈ sH, (((qE a).ker).comap G.toFirst) ^ nH a
      let qV : G.obj ⟶ Zb := G.toFirst ≫ c
      let fY : G.obj ⟶ Y := qV ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k))
      let Dline : G.obj.Modules := (Scheme.Modules.pullback fY).obj D₀
      let Vline : G.obj.Modules := (Scheme.Modules.pullback qV).obj JV.sheaf
      let Ltrue : G.obj.Modules := TauCeti.SheafOfModules.tensorProduct G.obj.sheaf Dline
        (TauCeti.SheafOfModules.tensorProduct G.obj.sheaf JH.sheaf Vline)
      let Uabs : (pullback Pu za).Opens := uY ⁻¹ᵁ
        ((BiranII.OriginalFirstPrebaseSurfaceZeroSection.originalFirstPrebaseSurfaceZeroSection π) ⁻¹ᵁ
          (BiranII.OriginalAbsoluteFirstCenterCover.originalAbsoluteFirstCenterOffSupport (π := π) I))
      let _Istr := (((Uabs.ι ≫ pullback.fst Pu za).ker).comap c).comap fCut
      let fBase := pullback.snd pE sZero
      let Ipre := originalFirstPrebaseStrictSurfaceImageIdeal
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns)
      let I₀ := Ipre.comap (fCut ≫ c)
      let gK : CommRingCat.of k ⟶ K :=
        ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of k) (Y := K)
          ((Ideal.Quotient.mk JC).comp (uE.comp (algebraMap k R)))
      ∀ (α : K ⟶ CommRingCat.of k), gK ≫ α = 𝟙 (CommRingCat.of k) →
      let b := L.toFirstZero
      let fZ := b ≫ fBase
      let Zk := pullback fZ (Spec.map α)
      let a : Zk ⟶ L.obj := pullback.fst fZ (Spec.map α)
      let Isel := (I₀.comap b).comap a
      let Mstrict : Isel.subscheme.Modules := (Scheme.Modules.pullback Isel.subschemeι).obj
        ((Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback L.toTotal).obj Ltrue))
      let upre := Ipre.subschemeι ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k))
      let Mpre : Ipre.subscheme.Modules := siteTensor ((Scheme.Modules.pullback upre).obj D₀) ((Scheme.Modules.pullback Ipre.subschemeι).obj JV.sheaf)
      ∃ e : Isel.subscheme ≅ Ipre.subscheme,
        e.hom ≫ Ipre.subschemeι = Isel.subschemeι ≫ a ≫ b ≫ fCut ≫ c ∧
        e.hom ≫ upre ≫ π = Isel.subschemeι ≫ pullback.snd fZ (Spec.map α) ∧
        Nonempty (Mstrict ≅ (Scheme.Modules.pullback e.hom).obj Mpre) := by
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut L
    B cV J2 c axis hGraph JV JH qV fY Dline Vline Ltrue Uabs _Istr fBase Ipre I₀ gK α hα b fZ Zk a Isel Mstrict upre Mpre
  obtain ⟨l,e,hl,hProj,hGround⟩ := actual_original_second_selected_strict_surface_prebase
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E V hOwn hOther α hα
  let jS : Isel.subscheme ⟶ G.obj := Isel.subschemeι ≫ a ≫ L.toTotal
  obtain ⟨eH⟩ := actual_original_second_selected_strict_horizontal_unit
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E sH nH V hOwn hOther α
  let f : Zb ⟶ Y := proj₁ ≫ pullback.fst π (originalParameterProjection k)
  let s : Isel.subscheme ⟶ Zb := e.hom ≫ Ipre.subschemeι
  have hs : jS ≫ qV = s := by
    calc
      _ = Isel.subschemeι ≫ a ≫ (L.toTotal ≫ G.toFirst) ≫ c := by simp only [jS,qV,Category.assoc]
      _ = Isel.subschemeι ≫ a ≫ (b ≫ fCut) ≫ c :=
        congrArg (fun g => Isel.subschemeι ≫ a ≫ g ≫ c) L.cartesian.w
      _ = _ := by simpa only [s,Category.assoc] using hProj.symm
  have hV : RegularPrincipalAroundEveryPoint JV :=
    actual_original_first_weighted_vertical_global_atlas
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) sV nV
  have hH : RegularPrincipalAroundEveryPoint JH :=
    actual_original_second_horizontal_weighted_ideal_regular_atlas
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E sH nH dir V hOwn hOther hGraph
  have hVf := ideal_hasNativeCofinalFrames JV hV
  obtain ⟨eLine⟩ := actual_native_strict_surface_line_factors jS qV f s hs D₀ JH.sheaf JV.sheaf
    hD₀ (ideal_hasNativeCofinalFrames JH hH) hVf eH
  let eComp : Mstrict ≅ (Scheme.Modules.pullback jS).obj Ltrue :=
    (Scheme.Modules.pullback Isel.subschemeι).mapIso ((pullbackComp a L.toTotal).app Ltrue) ≪≫
      (pullbackComp Isel.subschemeι (a ≫ L.toTotal)).app Ltrue
  let P₀ := (Scheme.Modules.pullback upre).obj D₀
  let Pᵥ := (Scheme.Modules.pullback Ipre.subschemeι).obj JV.sheaf
  obtain ⟨eP⟩ := actual_native_pullback_tensor_iso_of_cofinal_frames e.hom P₀ Pᵥ
    (pullback_hasNativeCofinalFrames upre D₀ hD₀)
    (pullback_hasNativeCofinalFrames Ipre.subschemeι JV.sheaf hVf)
  have hsf : e.hom ≫ upre = s ≫ f := (Category.assoc _ _ _).symm
  let eD : (Scheme.Modules.pullback e.hom).obj P₀ ≅ (Scheme.Modules.pullback (s ≫ f)).obj D₀ :=
    (pullbackComp e.hom upre).app D₀ ≪≫ (pullbackCongr hsf).app D₀
  let eV : (Scheme.Modules.pullback e.hom).obj Pᵥ ≅ (Scheme.Modules.pullback s).obj JV.sheaf :=
    (pullbackComp e.hom Ipre.subschemeι).app JV.sheaf
  let ePre : (Scheme.Modules.pullback e.hom).obj Mpre ≅
      siteTensor ((Scheme.Modules.pullback (s ≫ f)).obj D₀) ((Scheme.Modules.pullback s).obj JV.sheaf) :=
    eP ≪≫ TauCeti.SheafOfModules.tensorProductCongrLeft Isel.subscheme.sheaf
      (N := (Scheme.Modules.pullback e.hom).obj Pᵥ) eD ≪≫
      TauCeti.SheafOfModules.tensorProductCongrRight Isel.subscheme.sheaf
        (M := (Scheme.Modules.pullback (s ≫ f)).obj D₀) eV
  have hY := actual_original_first_prebase_absolute_zero_to_surface_readback
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  have hU : l ≫ uY = upre := by
    rw [hY]
    calc
      _ = (l ≫ m₀) ≫ f := by simp only [f,Category.assoc]
      _ = _ := congrArg (· ≫ f) hl
  have huG : uY ≫ π = pullback.snd Pu za :=
    (actual_original_first_prebase_surface_zero_section_cartesian π).lift_snd _ _ _
  have hPre : upre ≫ π = l ≫ pullback.snd Pu za := by
    rw [← hU,Category.assoc,huG]
  refine ⟨e,hProj,?_,⟨eComp ≪≫ eLine ≪≫ ePre.symm⟩⟩
  rw [hPre]
  exact hGround

end
end BiranII.OriginalSecondSelectedStrictWeightedLine
