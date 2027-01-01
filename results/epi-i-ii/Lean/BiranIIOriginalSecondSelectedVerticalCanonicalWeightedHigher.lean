import BiranIIOriginalSecondSelectedVerticalCanonicalWeightedLineGrounded
import BiranIIOriginalSecondSelectedVerticalPushforward
import BiranIINativeSelectedAtlasHigherVanishing

/-! Original selected marked vertical line: true higher vanishing
comparison with its actual weighted ideal on the very same Esel, not
with an independently chosen ordinary blowup. The same canonical
grounded plane and the literal direct image line are retained. -/
namespace BiranII.OriginalSecondSelectedVerticalCanonicalWeightedHigher
open BiranII.NativeWeightedLineDirectImage BiranII.OriginalSecondSelectedVerticalWeightedDirectImage
open BiranII.NativeSelectedLineProjectionFactors BiranII.OriginalSecondSelectedVerticalCover
open EPI.ActualSiteTensorSection
open BiranII.NativeIdealDirectImage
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

open BiranII.OriginalSecondPhysicalVerticalFactorInputs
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

open BiranII.OriginalSecondPhysicalVerticalWholeLineTrace
open BiranII.OriginalSecondSelectedVerticalCover
open BiranII.NativeSelectedLineProjectionFactors BiranII.NativeSelectedThreeFactorFrames
open BiranII.NativePullbackTrivialOnFrame
open scoped TensorProduct

open BiranII.OriginalSecondSelectedVerticalCanonicalWeightedLineImage BiranII.OriginalSecondSelectedVerticalLineGround
open BiranII.OriginalSecondSelectedVerticalCanonicalWeightedLineGrounded
open BiranII.OriginalSecondSelectedVerticalHorizontalAtlas
open BiranII.NativeSelectedAtlasHigherVanishing
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

def CanonicalWeightedHigherZeroIff {X Y' : Scheme.{u}}
    (N : X.Modules) (P : Y'.Modules) : Prop :=
  ∀ nHigher : ℕ, Subsingleton (Cohomology N (nHigher+2)) ↔
    Subsingleton (Cohomology P (nHigher+2))

theorem actual_original_selected_vertical_canonical_weighted_higher_zero_iff
    [Finite (Σ i, Marks i)] [IsSeparated π] (hProperFirst : IsProper Pu)
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] (i : ι)
    (hEtBase : Etale (E.ι ≫ mu t))
    (hs : Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k) ∈ E)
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
      let Jbase : X'.IdealSheafData := ∏ a ∈ s, (qE a).ker ^ weight a
      let JH : G.obj.IdealSheafData :=
        ∏ a ∈ s, (((qE a).ker).comap G.toFirst) ^ weight a
      let axis (a : Σ b, Marks b) (b : Fin 2) : C := uE (algebraMap k R (dir a b))
      ∀ (_hReg : ∀ (a : Marks i) (n : ℕ), IsLeftRegular
        (Ideal.Quotient.mk (J2 ⟨i,a⟩ ^ n) ((cV ⟨i,a⟩).hom (uE t))))
        (_hCut : ∀ a : Σ j, Marks j,
          fCut.ker.comap (V a).val.ι = (Jv a.1).comap (V a).val.ι)
        (_hGraph : ∀ a : Σ b, Marks b, ∃ φ : MvPolynomial (Fin 2) C →+* B a,
          J2 a = (RingHom.ker (MvPolynomial.eval (axis a))).map φ ∧
          φ.comp (MvPolynomial.C : C →+* MvPolynomial (Fin 2) C) = (cV a).hom ∧ φ.Flat),
        let Z : Scheme.{u} := pullback Pu z₀
        let m₀ : Z ⟶ Zb := pullback.fst Pu z₀
        let Ei : Scheme.{u} := pullback y (p i)
        let Eabs : Ei ⟶ Zb := pullback.fst y (p i) ≫ m₀
        let ground : Ei ⟶ Spec (CommRingCat.of k) := pullback.snd y (p i)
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
        let Ksel : Esel.IdealSheafData := (Jbase.comap eV).comap eSel
        let Lsel : Bsel.Modules := (Scheme.Modules.pullback gB).obj
          ((Scheme.Modules.pullback JG.subschemeι).obj Ltrue)
        let gK : CommRingCat.of k ⟶ K :=
          ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of k) (Y := K)
            ((Ideal.Quotient.mk JC).comp (uE.comp (algebraMap k R)))
        let rS : Esel ⟶ Spec (CommRingCat.of k) := pullback.snd fE (Spec.map α)
        ∀ (_hα : gK ≫ α = 𝟙 (CommRingCat.of k))
          (_hPoint : Spec.map α ≫ (sZero ≫ E.ι) = Spec.map (CommRingCat.ofHom r)),
        let Dsel : Esel.IdealSheafData := _Jcent.comap eSel
        ∀ (_hEInt : IsIntegral Esel) (_hW : (Dsel.support.compl : Set ↥Esel).Nonempty)
          (_hBInt : IsIntegral Bsel),
        ∃ bSel : Bsel ⟶ Esel, IsPullback gB bSel _bV eSel ∧ IsProper bSel ∧
          IsIso (nativeStructureDirectImage bSel) ∧
          ∃ (lE : Vbase ⟶ Ei) (eP : Ei ≅ PPlane),
            BiranII.OriginalFirstPlaneCoordinateWitness.OriginalFirstPlaneCoordinates
              (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
              (hI := hI) (avoid := avoid) (owns := owns) i coord hKer eP ∧
            eP.hom ≫ Proj.toSpecCoeff (R := k) PP = ground ∧
            JG.subschemeι ≫ g = (_bV ≫ lE) ≫ Eabs ∧
            IsIso ((eSel ≫ lE) ≫ eP.hom) ∧
            ((eSel ≫ lE) ≫ eP.hom) ≫ Proj.toSpecCoeff (R := k) PP = rS ∧
            (∃ eH : (Scheme.Modules.pushforward bSel).obj Hsel.sheaf ≅ Ksel.sheaf,
              eH.hom ≫ Ksel.sheafι ≫ nativeStructureDirectImage bSel =
                (Scheme.Modules.pushforward bSel).map Hsel.sheafι) ∧
            Nonempty (Lsel ≅ siteTensor ((Scheme.Modules.pullback bSel).obj
              ((Scheme.Modules.pullback ((eSel ≫ lE) ≫ eP.hom)).obj
                (Proj.twistingSheaf PP (weightV i : ℤ)))) Hsel.sheaf) ∧
            Nonempty ((Scheme.Modules.pushforward bSel).obj Lsel ≅ siteTensor
              ((Scheme.Modules.pullback ((eSel ≫ lE) ≫ eP.hom)).obj
                (Proj.twistingSheaf PP (weightV i : ℤ))) Ksel.sheaf) ∧
            CanonicalWeightedHigherZeroIff Lsel (siteTensor
                ((Scheme.Modules.pullback ((eSel ≫ lE) ≫ eP.hom)).obj
                  (Proj.twistingSheaf PP (weightV i : ℤ))) Ksel.sheaf) := by
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut fBase L
    z₀ y c Jv Vbase eV JG bV Jcent Wv Uv B inc cV J2 JB B₀ f qB Gr P₀ proj₀ Jbase JH axis
    hReg hCut hGraph Z m₀ Ei Eabs ground Jw g fY Dline Vline Ltrue PP PPlane
    α hOpen hFlat vE hvE fE Esel Bsel eSel gB Hsel Ksel Lsel gK rS hα hPoint Dsel hEInt hW hBInt
  let _ : IsIntegral Esel := hEInt
  let _ : IsIntegral Bsel := hBInt
  obtain ⟨bSel,HS,hProper,hη,lE,eP,hCanon,hProj,hRead,hIso,hGround,eH,eF,eImage⟩ :=
    actual_original_selected_vertical_canonical_weighted_line_grounded
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProperFirst t r M h0 E i hEtBase hs s weight dir
      D₀ hD₀ sV weightV hi U₀ p₀ _hp₀ _e₀ coord hKer hEtale
      V hOwn hOther hReg hCut hGraph α hOpen hFlat vE hvE hα hPoint
  let _ : IsIso ((eSel ≫ lE) ≫ eP.hom) := hIso
  let _ : IsLocallyNoetherian PPlane :=
    LocallyOfFiniteType.isLocallyNoetherian (Proj.toSpecCoeff (R := k) PP)
  let _ : IsLocallyNoetherian Esel :=
    LocallyOfFiniteType.isLocallyNoetherian ((eSel ≫ lE) ≫ eP.hom)
  have hWeak (a : Σ j, Marks j) : ∃ φ : MvPolynomial (Fin 2) C →+* B a,
      J2 a = (RingHom.ker (MvPolynomial.eval (axis a))).map φ := by
    obtain ⟨φ,hφ,_hCoeff,_hFlat⟩ := hGraph a
    exact ⟨φ,hφ⟩
  obtain ⟨lF,eQ,_frameProj,_frameRead,⟨eLine⟩⟩ :=
    actual_original_second_physical_vertical_whole_native_line_trace
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E i s weight dir
      D₀ sV weightV hi U₀ p₀ _hp₀ _e₀ coord hKer hEtale V hOwn hOther hReg hCut hWeak
  obtain ⟨bA,offSel,HSA,_hWS,hCov,hOff,hEach⟩ :=
    actual_original_selected_vertical_horizontal_atlas
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E i s weight dir
      V hOwn hOther hReg hCut hWeak α hOpen hFlat vE hvE
  let _ : IsOpenImmersion eSel :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (IsPullback.of_hasPullback fE (Spec.map α)).flip hOpen
  have hb : bA = bSel := (cancel_mono eSel).mp (HSA.w.symm.trans HS.w)
  subst bA
  let Hcut := JH.comap JG.subschemeι
  have hR : RegularPrincipalAroundEveryPoint Hcut :=
    actual_original_second_physical_vertical_horizontal_regular_atlas
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E i s weight dir
      V hOwn hOther hReg hCut (fun a : Marks i => hWeak ⟨i,a⟩)
  let Dpt := (Scheme.Modules.pullback (p i)).obj D₀
  let d : JG.subscheme ⟶ Spec (CommRingCat.of k) := (bV ≫ lF) ≫ ground
  let w : JG.subscheme ⟶ PPlane := (bV ≫ lF) ≫ eQ.hom
  let rP : Esel ⟶ PPlane := (eSel ≫ lF) ≫ eQ.hom
  have hOver : gB ≫ w = bSel ≫ rP := by
    simp only [w,rP,← Category.assoc]
    exact congrArg (fun (f : Bsel ⟶ Vbase) => (f ≫ lF) ≫ eQ.hom) HS.w
  let T := Proj.twistingSheaf PP (weightV i : ℤ)
  let xs : Option (Fin 2) → MvPolynomial (Option (Fin 2)) k := MvPolynomial.X
  have hxs (j : Option (Fin 2)) : xs j ∈ PP 1 := MvPolynomial.X_mem_homogeneousSubmodule j
  let Q (j : Option (Fin 2)) : PPlane.Opens := Proj.basicOpen PP (xs j)
  have hQ : (⨆ j, Q j) = ⊤ :=
    Proj.iSup_basicOpen_eq_top PP xs (MvPolynomial.irrelevant_eq_span_X (Option (Fin 2)) k).le
  let eT (j : Option (Fin 2)) : SheafOfModules.unit (Q j).toScheme.ringCatSheaf ≅ T.restrict (Q j).ι :=
    Proj.twistingSheaf.epiThinChartIso (𝒜 := PP) (weightV i : ℤ) (xs j) (hxs j)
  have hT : HasNativeCofinalFrames T := proj_hasNativeCofinalFrames xs hxs hQ (weightV i : ℤ)
  have hD : HasNativeCofinalFrames Dpt := pullback_hasNativeCofinalFrames (p i) D₀ hD₀
  obtain ⟨e₀⟩ := actual_native_point_fibre_trivial (p i) D₀ hD₀
  let M₀ := (Scheme.Modules.pullback JG.subschemeι).obj Ltrue
  let WS : Esel.Opens := eSel ⁻¹ᵁ Wv
  let n (a : Marks i) : ℕ := if (⟨i,a⟩ : Σ j, Marks j) ∈ s then weight ⟨i,a⟩ else 0
  have higher :=
    actual_native_selected_atlas_higher_zero_iff
      bSel gB d w rP hOver Dpt Hcut.sheaf M₀ T e₀ hD (ideal_hasNativeCofinalFrames Hcut hR) hT eLine
      Dsel hW WS offSel hOff _ _ (fun a : Marks i => eSel ⁻¹ᵁ Uv a) n hCov hEach Q hQ eT
  obtain ⟨eImg⟩ := eImage
  refine ⟨bSel,HS,hProper,hη,lE,eP,hCanon,hProj,hRead,hIso,hGround,eH,eF,⟨eImg⟩,?_⟩
  unfold CanonicalWeightedHigherZeroIff
  intro nHigher
  exact (higher nHigher).trans (Scheme.Modules.subsingleton_cohomology_congr eImg (nHigher+2))

end
end BiranII.OriginalSecondSelectedVerticalCanonicalWeightedHigher
