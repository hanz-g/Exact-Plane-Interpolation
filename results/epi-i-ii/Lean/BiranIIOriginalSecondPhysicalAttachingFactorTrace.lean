import BiranIIOriginalSecondPhysicalAttachingSeamLift
import BiranIIOriginalFirstPrebaseAttachingWeightedTrace

/-! The three actual summands of the original second-family line bundle are pulled to the exact same physical seam and their tensor is the original D₀ fibre times the projective line twist. This compares separately pulled factors; assembly of the pullback of a globally tensor-defined L also requires the monoidal comparison. -/
namespace BiranII.OriginalSecondPhysicalAttachingFactorTrace
open BiranII.OriginalSecondPhysicalAttachingSeamLift BiranII.OriginalFirstPrebaseAttachingWeightedTrace
open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter
open BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstCenterRelativeGlued BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalSecondPhysicalHorizontalWeightedTrace
open BiranII.OriginalSecondPhysicalAttachingSeamScalarBaseChange
open BiranII.OriginalSecondPhysicalHorizontalOffSeam BiranII.OffSupportIdealModule
open BiranII.OriginalSecondCutStrictSurfaceIdentity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
open BiranII.OriginalGluedSelectedZeroFiberMark
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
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
open BiranII.OriginalSecondRelativeReesPhysicalCutOffChart
open BiranII.OriginalSecondCenterPhysicalParameterZeroCover


open BiranII.OriginalFirstStrictSurfacePhysicalOffCenter
open BiranII.OriginalSecondRelativeReesPhysicalCutOffIso
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalFirstPrebaseSurfaceZeroSection
open BiranII.OriginalAbsoluteFirstCenterCover

local notation "z₀" => (BiranII.OriginalPointedCoordinateGraph.parameterZero (k := k))
local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)
local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv)
  (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv)
  (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mark" i:arg => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i)
local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))

theorem actual_original_second_attaching_three_factor_trace
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (D₀ : Y.Modules) (sV : Finset ι) (weightV : ι → ℕ)
    (hProper : IsProper Pu)
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = z₀)
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (s : Finset (Σ i, Marks i)) (weight : (Σ i, Marks i) → ℕ) (i : ι) (hi : i ∈ sV)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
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
      let _L : SecondPhysicalCut G.toFirst fCut := originalSecondRelativeReesPhysicalCut
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
      let c := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
      let Uabs : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
      let Istr := (((Uabs.ι ≫ pullback.fst Pu z₀).ker).comap c).comap fCut
      let JH : G.obj.IdealSheafData :=
        ∏ a ∈ s, (((qE a).ker).comap G.toFirst) ^ weight a
      let Eabs := pullback.fst uY (p i) ≫ pullback.fst Pu z₀
      let Jreal := ((Uabs.ι ≫ pullback.fst Pu z₀).ker).comap Eabs
      let Jv : X'.IdealSheafData := Eabs.ker.comap c
      let Jw : (Zb).IdealSheafData := ∏ b ∈ sV, ((mark b).ker.comap proj) ^ weightV b
      let toY : Zb ⟶ Y := proj ≫ pullback.fst π (originalParameterProjection k)
      let base : Jreal.subscheme ⟶ Spec (CommRingCat.of k) :=
        Jreal.subschemeι ≫ pullback.snd uY (p i)
      let Dline : G.obj.Modules := (Scheme.Modules.pullback ((G.toFirst ≫ c) ≫ toY)).obj D₀
      let Vline : G.obj.Modules := (Scheme.Modules.pullback (G.toFirst ≫ c)).obj Jw.sheaf
      let PLine : Scheme.{u} := Proj (MvPolynomial.homogeneousSubmodule
        {a : Option (Fin 2) // a ≠ none} k)
      let TW : PLine.Modules := Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule
        {a : Option (Fin 2) // a ≠ none} k) (weightV i : ℤ)
      ∃ vE : Jv.subscheme ⟶ F,
        vE ≫ fCut = Jv.subschemeι ∧
        let Rphys := Istr.comap vE
        ∃ (rAbs : Rphys.subscheme ⟶ Jreal.subscheme)
          (jG : Rphys.subscheme ⟶ G.obj)
          (eR : Jreal.subscheme ≅ PLine),
          jG ≫ G.toFirst = Rphys.subschemeι ≫ Jv.subschemeι ∧
          jG ≫ (G.toFirst ≫ c) = rAbs ≫ (Jreal.subschemeι ≫ Eabs) ∧
          let D := (Scheme.Modules.pullback jG).obj Dline
          let H := (Scheme.Modules.pullback jG).obj JH.sheaf
          let A := (Scheme.Modules.pullback jG).obj Vline
          let Dp := (Scheme.Modules.pullback (rAbs ≫ base)).obj
            ((Scheme.Modules.pullback (p i)).obj D₀)
          let Ap := (Scheme.Modules.pullback (rAbs ≫ eR.hom)).obj TW
          Nonempty (TauCeti.SheafOfModules.tensorProduct Rphys.subscheme.sheaf D
            (TauCeti.SheafOfModules.tensorProduct Rphys.subscheme.sheaf H A) ≅
            TauCeti.SheafOfModules.tensorProduct Rphys.subscheme.sheaf Dp Ap) := by
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut L c Uabs Istr JH
    Eabs Jreal Jv Jw toY base Dline Vline PLine TW
  obtain ⟨vE,hvE,rAbs,_rPhys,jG,_,hG,hRead,⟨eH⟩⟩ :=
    actual_original_physical_attaching_seam_lifts_to_second_family_with_horizontal_unit
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) hProper t r M h0 E s weight i V hOwn hOther
  obtain ⟨r₀,Hr,hD,_,_,_,_,_,eR,_,⟨_eD⟩,⟨eA⟩,_⟩ :=
    actual_original_first_prebase_attaching_D0_weighted_vertical_trace
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) D₀ sV weightV hProper i hi coord hKer hEtale
  let Rphys := Istr.comap vE
  let aAbs : Jreal.subscheme ⟶ Zb := Jreal.subschemeι ≫ Eabs
  let gFirst : G.obj ⟶ Zb := G.toFirst ≫ c
  have hDA : aAbs ≫ toY = base ≫ p i :=
    (congrArg (· ≫ toY) Hr.w).trans ((Category.assoc r₀ _ toY).trans hD)
  have hDF : jG ≫ (gFirst ≫ toY) = (rAbs ≫ base) ≫ p i :=
    (Category.assoc jG gFirst toY).symm.trans
      ((congrArg (· ≫ toY) hRead).trans
        ((Category.assoc rAbs aAbs toY).trans
          ((congrArg (rAbs ≫ ·) hDA).trans (Category.assoc rAbs base (p i)).symm)))
  refine ⟨vE,hvE,rAbs,jG,eR,hG,hRead,?_⟩
  intro DD HH VV DP VP
  let eD : DD ≅ DP :=
    (Scheme.Modules.pullbackComp jG (gFirst ≫ toY)).app D₀ ≪≫
      (Scheme.Modules.pullbackCongr hDF).app D₀ ≪≫
      ((Scheme.Modules.pullbackComp (rAbs ≫ base) (p i)).app D₀).symm
  let eV : VV ≅ VP :=
    (Scheme.Modules.pullbackComp jG gFirst).app Jw.sheaf ≪≫
      (Scheme.Modules.pullbackCongr hRead).app Jw.sheaf ≪≫
      ((Scheme.Modules.pullbackComp rAbs aAbs).app Jw.sheaf).symm ≪≫
      (Scheme.Modules.pullback rAbs).mapIso eA ≪≫
      (Scheme.Modules.pullbackComp rAbs eR.hom).app TW
  let Hunit : HH ≅ SheafOfModules.unit Rphys.subscheme.ringCatSheaf := eH
  let HV := TauCeti.SheafOfModules.tensorProductCongrLeft Rphys.subscheme.sheaf (N := VV) Hunit ≪≫
    TauCeti.SheafOfModules.tensorProductUnitIsoLeft Rphys.subscheme.sheaf VV ≪≫ eV
  exact ⟨TauCeti.SheafOfModules.tensorProductCongrRight Rphys.subscheme.sheaf (M := DD) HV ≪≫
    TauCeti.SheafOfModules.tensorProductCongrLeft Rphys.subscheme.sheaf (N := VP) eD⟩

end
end BiranII.OriginalSecondPhysicalAttachingFactorTrace
