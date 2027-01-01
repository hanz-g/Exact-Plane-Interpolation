import BiranIIOriginalSecondSelectedVerticalCanonicalLineFactors
import BiranIIOriginalSecondSelectedVerticalGivenLineAmbient
import BiranIIOriginalSecondSelectedCanonicalAttachingIdeal
import BiranIINativeRegularIdealSupportOffCenter
import BiranIINativeWeightedSelectedOffCenter
import BiranIINativeProjectiveHyperplaneRegularAtlasFlexible

namespace BiranII.OriginalSecondSelectedAttachingRestrictionGeometry
open BiranII.NativeSelectedLineProjectionFactors BiranII.OriginalSecondSelectedVerticalCover
open EPI.ActualSiteTensorSection
open EPI.ActualNativeRegularIdealPullback
open BiranII.RegularPrincipalIdealOpenCover BiranII.WeightedHorizontalComplement
open BiranII.SecondReesPhysicalCutCoverCore BiranII.SecondGraphIdealRegularAtlas
open BiranII.OriginalFirstNativeExceptionalIdealSheaf
open BiranII.OriginalSecondOwnAffineReesParameterCutProjCartesian
open scoped BigOperators
open BiranII.OriginalSecondPhysicalVerticalMarkedRees BiranII.OriginalSecondPhysicalVerticalOffRees
open BiranII.SecondPhysicalVerticalMarkedRange BiranII.OriginalFirstPhysicalSelectedVerticalCover
open BiranII.SecondReesPhysicalCutChartData
open BiranII.OriginalSecondRelativeReesPhysicalCutMarkedChart BiranII.OriginalSecondPhysicalVerticalComponent
open BiranII.OriginalFirstPhysicalSelectedVerticalCutIso BiranII.SecondPhysicalVerticalMarkedReesCore
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalSecondCenterPhysicalZeroSameChartIdeal
open AlgebraicGeometry.Scheme.IdealSheafData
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
open BiranII.OriginalFirstCenterRelativeGlued BiranII.OriginalAbsoluteFirstCenterCover
open BiranII.OriginalPointedCoordinateGraph

open BiranII.OriginalSecondRelativeReesBlowup
open BiranII.OriginalSecondCenterPhysicalParameterZeroMarks

open BiranII.OriginalSecondRelativeReesPhysicalCut
open BiranII.OriginalSecondOwnAffineParameterZeroChart
open BiranII.OriginalSecondOwnAffineReesParameterCutGraded
open BiranII.OriginalSecondOwnAffineReesParameterCutProjCartesian
open BiranII.OriginalSecondRelativeReesPhysicalCutMarkedComparison

open BiranII.OriginalFirstPrebaseWeightedVerticalFramedOpen
open BiranII.OriginalSecondPhysicalVerticalHorizontalRegularAtlas
open BiranII.OriginalSecondHorizontalRegularAtlas
open BiranII.VerticalWholeLineRegularHorizontal
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
attribute [local instance] MvPolynomial.gradedAlgebra

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv)
  (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv)
  (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mark" j:arg => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) j)
local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))

open BiranII.OriginalSecondPhysicalVerticalCanonicalWholeLineTrace
open BiranII.OriginalSecondSelectedVerticalCover
open BiranII.NativeSelectedLineProjectionFactors BiranII.NativeSelectedThreeFactorFrames
open BiranII.NativePullbackTrivialOnFrame
open scoped TensorProduct

open BiranII.OriginalSecondSelectedVerticalCanonicalLineFactors
open BiranII.OriginalSecondSelectedVerticalGivenLineAmbient
open BiranII.OriginalSecondSelectedCanonicalAttachingIdeal
open BiranII.NativeRegularIdealSupportOffCenter BiranII.NativeProjectiveHyperplaneRegularAtlasFlexible
open BiranII.NativeProjectiveHyperplaneIdealFrameFlexible
open Scheme.IdealSheafData
theorem actual_original_selected_attaching_restriction_geometry
    [Finite (Σ i, Marks i)] [IsSeparated π] (hProperFirst : IsProper Pu)
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (hEtBase : Etale (E.ι ≫ mu t))
    (hs : Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k) ∈ E) (i : ι)
    [DecidableEq (Σ a, Marks a)]
    (s : Finset (Σ a, Marks a)) (weight : (Σ a, Marks a) → ℕ)
    (dir : (Σ a, Marks a) → Fin 2 → k)
    (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) (sV : Finset ι) (weightV : ι → ℕ) (hi : i ∈ sV)
    (U₀ : Y.Opens) (p₀ : Spec (CommRingCat.of k) ⟶ U₀.toScheme)
    (_hp₀ : p₀ ≫ U₀.ι = p i)
    (_e₀ : (Scheme.Modules.pullback U₀.ι).obj D₀ ≅ SheafOfModules.unit U₀.toScheme.ringCatSheaf)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun j : Fin 2 => coord (MvPolynomial.X j)))
    (hEtale : Etale (Spec.map (CommRingCat.ofHom coord.toRingHom))) :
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
      let fBase : F ⟶ Spec K := pullback.snd pE sZero
      let _L : SecondPhysicalCut G.toFirst fCut := originalSecondRelativeReesPhysicalCut
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
      let z₀ := parameterZero (k := k)
      let y := originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
        (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns)
      let c := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
      let Jv (b : ι) : X'.IdealSheafData :=
        ((pullback.fst y (p b) ≫ pullback.fst Pu z₀).ker).comap c
      let Vbase : Scheme.{u} := (Jv i).subscheme
      let eV : Vbase ⟶ X' := (Jv i).subschemeι
      let JG := (Jv i).comap G.toFirst
      let _bV : JG.subscheme ⟶ Vbase :=
        ((Jv i).comapIso G.toFirst).hom ≫ pullback.snd G.toFirst eV
      let _Jcent : Vbase.IdealSheafData := (Jcenter t r M E).comap eV
      let _Wv : Vbase.Opens := eV ⁻¹ᵁ W
      let _Uv (a : Marks i) : Vbase.Opens := eV ⁻¹ᵁ U ⟨i,a⟩
      let B (a : Σ b, Marks b) : CommRingCat.{u} := Γ(X', U a)
      let _inc (a : Σ b, Marks b) : Spec (B a) ⟶ X' :=
        (show IsAffineOpen (U a) from (V a).property).fromSpec
      let cV (a : Σ b, Marks b) : C ⟶ B a := originalSecondOwnAffineBaseCoeff (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t E (V a)
      let J2 (a : Σ b, Marks b) : Ideal (B a) := originalFirstPhysicalSecondAffineIdeal (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E (V a)
      let JB (a : Σ b, Marks b) : Ideal (B a) := Ideal.span ({(cV a).hom (uE t)} : Set (B a))
      let B₀ (a : Σ b, Marks b) : CommRingCat.{u} := CommRingCat.of (B a ⧸ JB a)
      let f (a : Σ b, Marks b) : B a →+* B₀ a := Ideal.Quotient.mk (JB a)
      let _qB (a : Σ b, Marks b) : B a ⟶ B₀ a := ConcreteCategory.ofHom (C := CommRingCat)
        (X := B a) (Y := B₀ a) (f a)
      let _Gr (a : Σ b, Marks b) : grade (J2 a) →+*ᵍ grade ((J2 a).map (f a)) :=
        actualOriginalSecondOwnAffineReesParameterCutGraded (π := π)
          (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) t r M E (V a)
      let _P₀ (a : Σ b, Marks b) := Proj (grade ((J2 a).map (f a)))
      let _proj₀ (a : Σ b, Marks b) : _P₀ a ⟶ Spec (B₀ a) :=
        Proj.toSpecCoeff (R := B₀ a) (grade ((J2 a).map (f a)))
      let JH : G.obj.IdealSheafData :=
        ∏ a ∈ s, (((qE a).ker).comap G.toFirst) ^ weight a
      let axis (a : Σ b, Marks b) (b : Fin 2) : C := uE (algebraMap k R (dir a b))
      ∀ (_hReg : ∀ (a : Marks i) (n : ℕ), IsLeftRegular
        (Ideal.Quotient.mk (J2 ⟨i,a⟩ ^ n) ((cV ⟨i,a⟩).hom (uE t))))
        (_hCut : ∀ a : Σ j, Marks j,
          fCut.ker.comap (V a).val.ι = (Jv a.1).comap (V a).val.ι)
        (_hGraph : ∀ a : Σ b, Marks b, ∃ φ : MvPolynomial (Fin 2) C →+* B a,
          J2 a = (RingHom.ker (MvPolynomial.eval (axis a))).map φ),
        let Z : Scheme.{u} := pullback Pu z₀
        let m₀ : Z ⟶ Zb := pullback.fst Pu z₀
        let Ei : Scheme.{u} := pullback y (p i)
        let Eabs : Ei ⟶ Zb := pullback.fst y (p i) ≫ m₀
        let _ground : Ei ⟶ Spec (CommRingCat.of k) := pullback.snd y (p i)
        let Jw : (Zb).IdealSheafData := ∏ b ∈ sV, ((mark b).ker.comap proj) ^ weightV b
        let g : G.obj ⟶ Zb := G.toFirst ≫ c
        let fY : G.obj ⟶ Y := g ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
        let Dline : G.obj.Modules := (Scheme.Modules.pullback fY).obj D₀
        let Vline : G.obj.Modules := (Scheme.Modules.pullback g).obj Jw.sheaf
        let Ltrue : G.obj.Modules := TauCeti.SheafOfModules.tensorProduct G.obj.sheaf Dline
          (TauCeti.SheafOfModules.tensorProduct G.obj.sheaf JH.sheaf Vline)
        let PP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
        let PPlane : Scheme.{u} := Proj PP
        ∀ (α : K ⟶ CommRingCat.of k) (_hOpen : IsOpenImmersion (Spec.map α))
          (_hFlat : Flat (Spec.map α)) (vE : Vbase ⟶ F) (_hvE : vE ≫ fCut = eV),
        let fE : Vbase ⟶ Spec K := vE ≫ fBase
        let Esel : Scheme.{u} := pullback fE (Spec.map α)
        let Bsel : Scheme.{u} := pullback (_bV ≫ fE) (Spec.map α)
        let eSel : Esel ⟶ Vbase := pullback.fst fE (Spec.map α)
        let gB : Bsel ⟶ JG.subscheme := pullback.fst (_bV ≫ fE) (Spec.map α)
        let Hsel : Bsel.IdealSheafData := (JH.comap JG.subschemeι).comap gB
        let Lsel : Bsel.Modules := (Scheme.Modules.pullback gB).obj
          ((Scheme.Modules.pullback JG.subschemeι).obj Ltrue)

        let gK : CommRingCat.of k ⟶ K :=
          ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of k) (Y := K)
            ((Ideal.Quotient.mk JC).comp (uE.comp (algebraMap k R)))
        let rS : Esel ⟶ Spec (CommRingCat.of k) := pullback.snd fE (Spec.map α)
        ∀ (_hα : gK ≫ α = 𝟙 (CommRingCat.of k))
          (_hPoint : Spec.map α ≫ (sZero ≫ E.ι) = Spec.map (CommRingCat.ofHom r)),
        let Ua : Z.Opens := y ⁻¹ᵁ ((BiranII.OriginalFirstPrebaseSurfaceZeroSection.originalFirstPrebaseSurfaceZeroSection π) ⁻¹ᵁ
          originalAbsoluteFirstCenterOffSupport (π := π) I)
        let Ipre := (Ua.ι ≫ m₀).ker
        let I_B : Bsel.IdealSheafData := Ipre.comap ((gB ≫ JG.subschemeι) ≫ g)
        ∃ (bSel : Bsel ⟶ Esel) (lE : Vbase ⟶ Ei) (eP : Ei ≅ PPlane),
          IsPullback gB bSel _bV eSel ∧
          BiranII.OriginalFirstPlaneCoordinateWitness.OriginalFirstPlaneCoordinates
            (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
            (hI := hI) (avoid := avoid) (owns := owns) i coord hKer eP ∧
          (eSel ≫ lE) ≫ Eabs = (eSel ≫ eV) ≫ c ∧
          let w := (eSel ≫ lE) ≫ eP.hom
          IsIso w ∧ w ≫ Proj.toSpecCoeff (R := k) PP = rS ∧
          (nativeHyperplaneIdeal (k := k) (none : Option (Fin 2))).comap (bSel ≫ w) = I_B ∧
          RegularPrincipalAroundEveryPoint I_B ∧ HasNativeCofinalFrames Hsel.sheaf ∧
          Nonempty (Lsel ≅ siteTensor ((Scheme.Modules.pullback bSel).obj
            ((Scheme.Modules.pullback w).obj (Proj.twistingSheaf PP (weightV i : ℤ)))) Hsel.sheaf) ∧
          ∃ off : (eSel ⁻¹ᵁ _Wv).toScheme ⟶ Bsel,
            IsPullback (𝟙 (eSel ⁻¹ᵁ _Wv).toScheme) off (eSel ⁻¹ᵁ _Wv).ι bSel ∧
            (((nativeHyperplaneIdeal (k := k) (none : Option (Fin 2))).comap w).support : Set ↥Esel) ⊆
              (eSel ⁻¹ᵁ _Wv) ∧ Hsel.comap off = ⊤
 := by
  classical
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut fBase L
    z₀ y c Jv Vbase eV JG bV Jcent Wv Uv B inc cV J2 JB B₀ f qB Gr P₀ proj₀ JH axis
    hReg hCut hGraph Z m₀ Ei Eabs ground Jw g fY Dline Vline Ltrue PP PPlane
    α hOpen hFlat vE hvE fE Esel Bsel eSel gB Hsel Lsel gK rS hα hPoint Ua Ipre I_B
  obtain ⟨bSel,HS,lE,eP,hCanon,hProj,hRead,⟨eL⟩⟩ :=
    actual_original_selected_vertical_same_line_projection_factors_canonical
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E i s weight dir
      D₀ hD₀ sV weightV hi U₀ p₀ _hp₀ _e₀ coord hKer hEtale V hOwn hOther
      hReg hCut hGraph α hOpen hFlat vE hvE
  obtain ⟨p',off,HS',hWS,_hCover,HO⟩ :=
    actual_original_selected_vertical_cover_from_same_selected_plane
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E i V hOwn hOther
      hReg hCut α hOpen hFlat vE hvE
  let _ : IsOpenImmersion eSel := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (IsPullback.of_hasPullback fE (Spec.map α)).flip hOpen
  have hp' : p' = bSel := (cancel_mono eSel).mp (HS'.w.symm.trans HS.w)
  subst p'
  let Wsel := eSel ⁻¹ᵁ Wv
  let jSel := eSel ≫ eV
  let Csel := (Jcenter t r M E).comap jSel
  have hWS' : Wsel = Csel.support.compl := by
    change Wsel = ((Jcenter t r M E).comap (eSel ≫ eV)).support.compl
    rw [comap_comp]
    exact hWS
  have hBV : JG.subschemeι ≫ G.toFirst = bV ≫ eV := by
    rw [← Scheme.IdealSheafData.comapIso_hom_fst (Jv i) G.toFirst]
    exact (Category.assoc _ _ _).trans
      ((congrArg (((Jv i).comapIso G.toFirst).hom ≫ ·)
        (pullback.condition (f := G.toFirst) (g := eV))).trans (Category.assoc _ _ _).symm)
  have hSquare : gB ≫ bV = bSel ≫ eSel := HS.w
  have hReadRaw : JG.subschemeι ≫ g = (bV ≫ lE) ≫ Eabs := hRead
  have hReadTyped : JG.subschemeι ≫ g = bV ≫ (lE ≫ Eabs) :=
    hReadRaw.trans (Category.assoc bV lE Eabs)
  have hRead1 : (bSel ≫ (eSel ≫ lE)) ≫ Eabs = gB ≫ (JG.subschemeι ≫ g) := by
    calc
      (bSel ≫ (eSel ≫ lE)) ≫ Eabs = (bSel ≫ eSel) ≫ (lE ≫ Eabs) := by
        simp only [Category.assoc]
      _ = (gB ≫ bV) ≫ (lE ≫ Eabs) := congrArg (fun a => a ≫ (lE ≫ Eabs)) hSquare.symm
      _ = gB ≫ (bV ≫ (lE ≫ Eabs)) := Category.assoc _ _ _
      _ = _ := congrArg (gB ≫ ·) hReadTyped.symm
  have hRead2 : gB ≫ (JG.subschemeι ≫ g) = (bSel ≫ jSel) ≫ c := by
    change gB ≫ (JG.subschemeι ≫ (G.toFirst ≫ c)) = (bSel ≫ (eSel ≫ eV)) ≫ c
    calc
      gB ≫ (JG.subschemeι ≫ (G.toFirst ≫ c)) =
          gB ≫ ((JG.subschemeι ≫ G.toFirst) ≫ c) :=
        congrArg (gB ≫ ·) (Category.assoc JG.subschemeι G.toFirst c).symm
      _ = gB ≫ ((bV ≫ eV) ≫ c) := congrArg (fun a => gB ≫ (a ≫ c)) hBV
      _ = (gB ≫ bV) ≫ (eV ≫ c) := by simp only [Category.assoc]
      _ = (bSel ≫ eSel) ≫ (eV ≫ c) := congrArg (fun a => a ≫ (eV ≫ c)) hSquare
      _ = _ := by simp only [Category.assoc]
  have hO : off ≫ bSel = Wsel.ι := HO.w.symm.trans (Category.id_comp _)
  obtain ⟨hIso,hGround,hAmb⟩ :=
    actual_original_selected_vertical_given_line_same_ground_and_ambient
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProperFirst t r M E h0 hEtBase hs i coord hKer hEtale
      α vE hα hPoint hOpen hFlat hvE bSel Wsel off hWS' hO lE eP hProj (hRead1.trans hRead2)
  let w := (eSel ≫ lE) ≫ eP.hom
  let I_E := Ipre.comap (jSel ≫ c)
  let Htarget : PPlane.IdealSheafData := nativeHyperplaneIdeal (k := k) (none : Option (Fin 2))
  obtain ⟨hIE,hDisj⟩ :=
    actual_original_selected_canonical_attaching_ideal
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProperFirst t r M E h0 i coord hKer hEtale
      α vE lE eP hCanon hAmb
  have hIB : I_B = I_E.comap bSel := by
    change Ipre.comap ((gB ≫ JG.subschemeι) ≫ g) = (Ipre.comap (jSel ≫ c)).comap bSel
    have hb : (gB ≫ JG.subschemeι) ≫ g = (bSel ≫ jSel) ≫ c :=
      (Category.assoc gB JG.subschemeι g).trans hRead2
    rw [hb,Category.assoc,comap_comp]
  let _ : IsIso w := hIso
  have hIETyped : I_E = Htarget.comap w := hIE
  have hRegE : RegularPrincipalAroundEveryPoint I_E := by
    rw [hIETyped]
    exact regular_principal_ideal_of_flat_pullback w Htarget
      (actual_native_hyperplane_regular_atlas (k := k) (none : Option (Fin 2)))
  have hSup : (I_E.support : Set ↥Esel) ⊆ Wsel := by
    intro x hx
    rw [hWS']
    exact fun h => Set.disjoint_left.mp hDisj hx h
  have hRegB : RegularPrincipalAroundEveryPoint I_B := by
    rw [hIB]
    exact actual_regular_principal_pullback_support_on_identity bSel I_E hRegE Wsel off HO hSup
  have hHD : Htarget.comap (bSel ≫ w) = I_B := by
    rw [comap_comp,← hIETyped,← hIB]
  let Hcut := JH.comap JG.subschemeι
  have hR : RegularPrincipalAroundEveryPoint Hcut :=
    actual_original_second_physical_vertical_horizontal_regular_atlas
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E i s weight dir
      V hOwn hOther hReg hCut (fun a : Marks i => hGraph ⟨i,a⟩)
  let _ : IsOpenImmersion gB := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (IsPullback.of_hasPullback (bV ≫ fE) (Spec.map α)).flip hOpen
  have hHS : RegularPrincipalAroundEveryPoint Hsel :=
    regular_principal_ideal_of_flat_pullback gB Hcut hR
  let Q : (Σ j, Marks j) → X'.IdealSheafData := fun j => (qE j).ker
  let Ksel : Esel.IdealSheafData := ((∏ a ∈ s, (Q a) ^ weight a).comap eV).comap eSel
  have hHK : Hsel = Ksel.comap bSel :=
    BiranII.NativeBaseWeightedIdealTwoCuts.actual_native_weighted_total_pullback_two_squares
      G.toFirst eV JG.subschemeι bV eSel gB bSel hBV HS.w Q s weight
  have hD (a : Σ j, Marks j) : Jcenter t r M E ≤ Q a := by
    change (⨅ b, (qE b).ker) ≤ (qE a).ker
    exact iInf_le _ _
  obtain ⟨hOffH,_⟩ := BiranII.NativeWeightedSelectedOffCenter.actual_native_weighted_selected_off_center
    (Jcenter t r M E) Q hD s weight eV eSel bSel Wsel off HO hWS Hsel hHK
  have hHyperOff : ((Htarget.comap w).support : Set ↥Esel) ⊆ Wsel := by
    rw [← hIETyped]
    exact hSup
  exact ⟨bSel,lE,eP,HS,hCanon,hAmb,hIso,hGround,hHD,hRegB,
    ideal_hasNativeCofinalFrames Hsel hHS,⟨eL⟩,off,HO,hHyperOff,hOffH⟩
end
end BiranII.OriginalSecondSelectedAttachingRestrictionGeometry
