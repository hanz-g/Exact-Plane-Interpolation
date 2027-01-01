import BiranIIOriginalSecondHorizontalRegularAtlas
import BiranIIOriginalFirstWeightedVerticalGlobalAtlas
import BiranIINativeOfficialOrdinaryMarkedSignedNormalization
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

/-! Original II Prop2.1, actual native Cartier generators on the
same original selected second marked total model. Singleton original
local regular atlases prove actual Cartier classes of each literal
vertical and horizontal marked generator. Every original weighted
Ltrue module is the underlying native invertible tensor, with exact
Picard product for all nonnegative integer weights and common D0.
The primitive native line classes are fixed before all weights. -/
namespace BiranII.NativeOriginalDncRelativeCartierGenerators
open EPI.ActualNativeRegularIdealPullback
open BiranII.RegularPrincipalIdealOpenCover BiranII.WeightedHorizontalComplement
open BiranII.SecondReesPhysicalCutCoverCore BiranII.SecondGraphIdealRegularAtlas
open BiranII.OriginalSecondPhysicalHorizontalOffSeam BiranII.OffSupportIdealModule
open BiranII.OriginalSecondCutStrictSurfaceIdentity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
open BiranII.OriginalGluedSelectedZeroFiberMark
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

variable {k R : Type u} [Field k] [CommRing R] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Fintype ι]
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

open BiranII.OriginalFirstPhysicalSecondOwnMarkCartesian
open BiranII.OriginalFirstPhysicalSecondOwnMarkKernel
open BiranII.OriginalFirstNativeExceptionalIdealSheaf


open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open Scheme.IdealSheafData
open BiranII.OriginalSecondHorizontalRegularAtlas
open BiranII.OriginalFirstCenterRelativeGlued BiranII.OriginalFirstWeightedVerticalGlobalAtlas
open BiranII.NativeOfficialOrdinaryMarkedSignedNormalization

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj₁" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_native_original_dnc_relative_cartier_generators
    [Fintype (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = z₀)
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (dir : (Σ i, Marks i) → Fin 2 → k) :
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
      let Hgen (a : Σ i, Marks i) : G.obj.IdealSheafData := (qE a).ker.comap G.toFirst
      let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
      let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
      let B (a : Σ i, Marks i) : CommRingCat.{u} := Γ(X', U a)
      let J2 (a : Σ i, Marks i) : Ideal (B a) := originalFirstPhysicalSecondAffineIdeal
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E (V a)
      let axis (a : Σ i, Marks i) (j : Fin 2) : C := uE (algebraMap k R (dir a j))
      ∀ (_hGraph : ∀ a, ∃ φ : MvPolynomial (Fin 2) C →+* B a,
          J2 a = (RingHom.ker (MvPolynomial.eval (axis a))).map φ),

        let Vgen (i : ι) : (Zb).IdealSheafData :=
          ((BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark
            (π := π) (p := p) (hbase := hbase) i).ker).comap proj₁
        let c := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
        let qV : G.obj ⟶ Zb := G.toFirst ≫ c
        let fY : G.obj ⟶ Y := qV ≫ (proj₁ ≫ pullback.fst π (originalParameterProjection k))
        ∃ (hV : ∀ i, (Vgen i).IsEffectiveCartier) (hH : ∀ a, (Hgen a).IsEffectiveCartier),
          ∀ (D₀ : InvertibleSheaf Y) (nV : ι → ℕ) (nH : (Σ i, Marks i) → ℕ),
            let JV : (Zb).IdealSheafData := ∏ i, (Vgen i)^nV i
            let JH : G.obj.IdealSheafData := ∏ a, (Hgen a)^nH a
            let Ltrue : G.obj.Modules := TauCeti.SheafOfModules.tensorProduct G.obj.sheaf
              ((Scheme.Modules.pullback fY).obj D₀.obj)
              (TauCeti.SheafOfModules.tensorProduct G.obj.sheaf JH.sheaf
                ((Scheme.Modules.pullback qV).obj JV.sheaf))
            ∃ T : InvertibleSheaf G.obj,
              T.obj = Ltrue ∧
              mk T = LineBundleClass.pullback fY (mk D₀) *
                ((∏ a, mk (hH a).toInvertibleSheaf ^ (nH a : ℤ)) *
                 LineBundleClass.pullback qV (∏ i, mk (hV i).toInvertibleSheaf ^ (nV i : ℤ))) := by
  classical
  intro S X₀ pX X' V U W D qE hOwn hOther G Hgen C uE B J2 axis hGraph Vgen c qV fY
  have hV (i : ι) : (Vgen i).IsEffectiveCartier := by
    have hReg := actual_original_first_weighted_vertical_global_atlas
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) ({i} : Finset ι) (fun _ => 1)
    have hOne : RegularPrincipalAroundEveryPoint (Vgen i) := by
      simpa only [Finset.prod_singleton,pow_one,Vgen] using hReg
    intro x
    obtain ⟨U,hx,a,ha,hEq⟩ := hOne x
    exact ⟨U,hx,a,(Commute.isRegular_iff (fun z => mul_comm a z)).mp ha,hEq⟩
  have hH (a : Σ i, Marks i) : (Hgen a).IsEffectiveCartier := by
    have hReg := actual_original_second_horizontal_weighted_ideal_regular_atlas
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E ({a} : Finset (Σ i, Marks i))
      (fun _ => 1) dir V hOwn hOther hGraph
    have hOne : RegularPrincipalAroundEveryPoint (Hgen a) := by
      simpa only [Finset.prod_singleton,pow_one,Hgen] using hReg
    intro x
    obtain ⟨U,hx,b,hb,hEq⟩ := hOne x
    exact ⟨U,hx,b,(Commute.isRegular_iff (fun z => mul_comm b z)).mp hb,hEq⟩
  refine ⟨hV,hH,?_⟩
  intro D₀ nV nH JV JH Ltrue
  let hJV : JV.IsEffectiveCartier := TauCeti.isEffectiveCartier_prod (s := Finset.univ)
    (fun i _ => TauCeti.isEffectiveCartier_pow (hV i) (nV i))
  let hJH : JH.IsEffectiveCartier := TauCeti.isEffectiveCartier_prod (s := Finset.univ)
    (fun a _ => TauCeti.isEffectiveCartier_pow (hH a) (nH a))
  let T := InvertibleSheaf.tensorProduct
    ((InvertibleSheaf.pullback fY).obj D₀)
    (InvertibleSheaf.tensorProduct hJH.toInvertibleSheaf
      ((InvertibleSheaf.pullback qV).obj hJV.toInvertibleSheaf))
  have hClassV : mk hJV.toInvertibleSheaf = ∏ i, mk (hV i).toInvertibleSheaf ^ (nV i : ℤ) :=
    actual_cartier_product_nat_class Vgen hV nV
  have hClassH : mk hJH.toInvertibleSheaf = ∏ a, mk (hH a).toInvertibleSheaf ^ (nH a : ℤ) :=
    actual_cartier_product_nat_class Hgen hH nH
  refine ⟨T,rfl,?_⟩
  change mk ((InvertibleSheaf.pullback fY).obj D₀) *
    (mk hJH.toInvertibleSheaf * mk ((InvertibleSheaf.pullback qV).obj hJV.toInvertibleSheaf)) = _
  simp only [← pullback_mk,hClassV,hClassH]

end
end BiranII.NativeOriginalDncRelativeCartierGenerators
