import BiranIIOriginalSecondSelectedCentralFixedResidueSeamRoster
import BiranIINativeCentralAttachingSeamHOneZero

import BiranIINativeAttachingBinaryPrincipalPartsFlasque

/-! Original same selected residue seam line, all H^(d+2) vanish for every marked seam. Exact geometry and selected line unchanged. -/
namespace BiranII.NativeCentralAttachingSeamHigherZeroTransport
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open BiranII.NativeClosedLineDiagram BiranII.NativeIsoUniversalQuotientLift
open BiranII.NativeAttachingBinaryProjectiveFractions BiranII.NativeAttachingBinaryProjectiveForms
open BiranII.NativeStandardProjectivePlaneIntegral BiranII.NativeAttachingBinaryHOneZero
open BiranII.NativeClosedImmersionCohomology BiranII.NativeAttachingBinaryPrincipalPartsFlasque
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_native_central_attaching_seam_pushpull_higher_zero
    (k : Type u) [Field k] {X : Scheme.{u}} (rX : X ⟶ Spec (CommRingCat.of k))
    (I J : X.IdealSheafData) (M : X.Modules) (_hM : HasNativeCofinalFrames M) (n d : ℕ)
    (e : (I ⊔ J).subscheme ≅ Proj (attachingGrading k))
    (hGround : e.hom ≫ Proj.toSpecCoeff (R := k) (attachingGrading k) =
      (I ⊔ J).subschemeι ≫ rX)
    (eLine : (pullback (I ⊔ J).subschemeι).obj M ≅
      (pullback e.hom).obj (Proj.twistingSheaf (attachingGrading k) (n:ℤ))) :
    Subsingleton (Cohomology (nativePushPullLine (I ⊔ J).subschemeι M) (d+2)) := by
  let P := Proj (attachingGrading k)
  let T := Proj.twistingSheaf (attachingGrading k) (n:ℤ)
  let R := (I ⊔ J).subscheme
  let j := (I ⊔ J).subschemeι
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
  let _ : P.Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) (attachingGrading k)⟩
  let _ : R.Over (Spec (CommRingCat.of k)) := ⟨j ≫ rX⟩
  let _ : j.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  let _ : e.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hGround⟩
  let B := (pullback e.hom).obj T
  let u := nativeCohomologyPushforwardBaseLinearEquiv j k ((pullback j).obj M) (d+2)
  let v := cohomologyBaseLinearEquivOfIso k eLine (d+2)
  let w := nativeCohomologyPushforwardBaseLinearEquiv e.hom k B (d+2)
  let t := cohomologyBaseLinearEquivOfIso k (nativeActualIsoPushPullUnit e T) (d+2)
  let F := u.trans (v.trans (w.symm.trans t.symm))
  let hP : Subsingleton (Cohomology T (d+2)) := actual_native_attaching_binary_higher_zero k (n:ℤ) d
  exact ⟨fun a b => F.injective (hP.elim _ _)⟩

end
end BiranII.NativeCentralAttachingSeamHigherZeroTransport

namespace BiranII.OriginalSecondSelectedCentralFixedResidueSeamHigherZero
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
open BiranII.OriginalGluedSelectedZeroFiberMark
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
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

local notation "Zb" => (BiranII.OriginalFirstCenterRelativeGlued.originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "za" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu za)
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)
local notation "strictI" => (originalFirstPrebaseStrictSurfaceImageIdeal (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff (v := v i) (p := p i)
  (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))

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

open BiranII.OriginalSecondWholeWeightedKCofinal BiranII.OriginalSecondSelectedCentralClosedIdealInputs
open BiranII.OriginalSecondSelectedCentralFixedResidueFramed
open BiranII.OriginalSecondSelectedCentralAttachingActualLine
open BiranII.NativeCentralAttachingLineComparison
open BiranII.OriginalSecondSelectedCentralFixedResidueSeamRoster BiranII.NativeCentralAttachingSeamHOneZero
open BiranII.OriginalSecondSelectedVerticalRosterIntegral
open BiranII.NativeRationalPointFrameChoice
attribute [local instance] MvPolynomial.gradedAlgebra

open BiranII.OriginalSecondSelectedCentralWeightedLineSections

/-- Rigid spelling of the exact original all-marked, all-degree conclusion.
Only the final proposition is named, with no new geometric premise. -/
def SelectedAllSeamsHigherZero {X : Scheme.{u}} {labels : Type w}
    (A : X.IdealSheafData) (B : labels → X.IdealSheafData) (T : X.Modules) : Prop :=
  HasNativeCofinalFrames T ∧
    ∀ i : labels, ∀ d : ℕ, Subsingleton (Cohomology (nativePushPullLine (A ⊔ B i).subschemeι T) (d+2))

theorem actual_original_second_selected_fixed_residue_seam_higher_zero
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (hEtBase : Etale (E.ι ≫ mu t))
    (hPoint : Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k) ∈ E)
    (hProper : IsProper Pu)
    (hCoordinates : ∀ i : ι, ∃ coord : MvPolynomial (Fin 2) k →ₐ[k] A i,
      (RingHom.ker (AlgHom.toRingHom (ρi i)) =
        Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a))) ∧
      Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord))))
    [DecidableEq (Σ i, Marks i)]
    (sH : Finset (Σ i, Marks i)) (nH : (Σ i, Marks i) → ℕ)
    (dir : (Σ i, Marks i) → Fin 2 → k)
    (sV : Finset ι) (nV : ι → ℕ) (hAll : ∀ i, i ∈ sV)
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
      let g : CommRingCat.of k ⟶ K :=
        ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of k) (Y := K)
          ((Ideal.Quotient.mk JC).comp (uE.comp (algebraMap k R)))
      let sZero : Spec K ⟶ E.toScheme := Spec.map jC ≫ E.toScheme.isoSpec.inv
      let F : Scheme.{u} := pullback pE sZero
      let fBase : F ⟶ Spec K := pullback.snd pE sZero
      let fCut : F ⟶ X' := pullback.fst pE sZero
      let L : SecondPhysicalCut G.toFirst fCut := originalSecondRelativeReesPhysicalCut
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
      let B : (Σ i, Marks i) → CommRingCat.{u} := fun a => Γ(X', U a)
      let cV : ∀ a, C ⟶ B a := fun a => originalSecondOwnAffineBaseCoeff (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t E (V a)
      let J2 : ∀ a, Ideal (B a) := fun a => originalFirstPhysicalSecondAffineIdeal
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E (V a)
      let τV : ∀ a, B a := fun a => (cV a).hom (uE t)
      let c : X' ⟶ Zb := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
      let Jv (i : ι) : X'.IdealSheafData := (emb i).ker.comap c
      let I₀ : F.IdealSheafData := (strictI).comap (fCut ≫ c)
      let axis (a : Σ i, Marks i) (j : Fin 2) : C := uE (algebraMap k R (dir a j))
      ∀ (_hGraph : ∀ a, ∃ φ : MvPolynomial (Fin 2) C →+* B a,
          J2 a = (RingHom.ker (MvPolynomial.eval (axis a))).map φ)
        (_hReg : ∀ (a : Σ i, Marks i) (n : ℕ),
        IsLeftRegular (Ideal.Quotient.mk ((J2 a) ^ n) (τV a)))
        (_hCut : ∀ a : Σ i, Marks i,
          fCut.ker.comap (V a).val.ι = (Jv a.1).comap (V a).val.ι),
      let Istrict : L.obj.IdealSheafData := I₀.comap L.toFirstZero
      let Inv (i : ι) : L.obj.IdealSheafData := ((Jv i).comap G.toFirst).comap L.toTotal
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
      let N₀ : L.obj.Modules := (Scheme.Modules.pullback L.toTotal).obj Ltrue
      ∀ (α : K ⟶ CommRingCat.of k)
        (_hα : g ≫ α = 𝟙 (CommRingCat.of k))
        (_hResidue : Spec.map α ≫ (sZero ≫ E.ι) = Spec.map (CommRingCat.ofHom r)),
        let fZ := L.toFirstZero ≫ fBase
        let Zk : Scheme.{u} := pullback fZ (Spec.map α)
        let a : Zk ⟶ L.obj := pullback.fst fZ (Spec.map α)
        let Isel : Zk.IdealSheafData := Istrict.comap a
        let Jsel (i : ι) : Zk.IdealSheafData := (Inv i).comap a
        let Mcentral := (Scheme.Modules.pullback a).obj N₀
        let _rZ : Zk ⟶ Spec (CommRingCat.of k) := pullback.snd fZ (Spec.map α)
        SelectedAllSeamsHigherZero Isel Jsel Mcentral := by
  intro _S _X₀ _pX _X' V _U _W _D _qE hOwn hOther _G _pE _C _uE _JC _K _jC _g _sZero _F _fBase _fCut _L
    _B _cV _J2 _τV _c _Jv _I₀ _axis hGraph hReg hCut _Istrict _Inv _JV _JH _qV _fY _Dline _Vline _Ltrue _N₀ α hα hResidue
    _fZ _Zk _a Isel Jsel Mcentral rZ
  have h : HasNativeCofinalFrames Mcentral ∧
      ∀ i : ι, RetainedAttachingLineComparison k rZ (Isel ⊔ Jsel i).subschemeι Mcentral (nV i) :=
    actual_original_second_selected_fixed_residue_seam_roster
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E hEtBase hPoint hProper hCoordinates
      sH nH dir sV nV hAll D₀ hD₀ V hOwn hOther hGraph hReg hCut α hα hResidue
  obtain ⟨hFrame,hRoster⟩ := h
  refine ⟨hFrame,?_⟩
  intro i d
  obtain ⟨e,hGround,⟨eLine⟩⟩ := hRoster i
  exact BiranII.NativeCentralAttachingSeamHigherZeroTransport.actual_native_central_attaching_seam_pushpull_higher_zero k rZ
    Isel (Jsel i) Mcentral hFrame (nV i) d e hGround eLine
end
end BiranII.OriginalSecondSelectedCentralFixedResidueSeamHigherZero
