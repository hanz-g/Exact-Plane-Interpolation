import BiranIIOriginalSecondRelativeReesPhysicalCutMarkedInputs
import BiranIISecondReesPhysicalCutCube

/-! The actual marked cut chart comparison: the two true projections
and their two Cartesian faces. No IsOpenImmersion synthesis in the cube. -/
namespace BiranII.OriginalSecondRelativeReesPhysicalCutMarkedComparison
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
open BiranII.SecondReesPhysicalCutCube
open BiranII.OriginalSecondRelativeReesPhysicalCutMarkedInputs

theorem actual_original_second_rees_marked_cut_comparison
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] :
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
      ∀ a : Σ i, Marks i,
        let B : CommRingCat.{u} := Γ(X', U a)
        let inc : Spec B ⟶ X' := (show IsAffineOpen (U a) from (V a).property).fromSpec
        let cV : C ⟶ B := originalSecondOwnAffineBaseCoeff (π := π)
          (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) t E (V a)
        let J2 : Ideal B := originalFirstPhysicalSecondAffineIdeal (π := π)
          (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) t r M E (V a)
        let JB : Ideal B := Ideal.span ({cV.hom (uE t)} : Set B)
        let B₀ : CommRingCat.{u} := CommRingCat.of (B ⧸ JB)
        let f : B →+* B₀ := Ideal.Quotient.mk JB
        let qB : B ⟶ B₀ := ConcreteCategory.ofHom (C := CommRingCat) (X := B) (Y := B₀) f
        let Gr : grade J2 →+*ᵍ grade (J2.map f) :=
          actualOriginalSecondOwnAffineReesParameterCutGraded (π := π)
            (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
            (hI := hI) (avoid := avoid) (owns := owns) t r M E (V a)
        let P := Proj (grade J2)
        let P₀ := Proj (grade (J2.map f))
        let _proj : P ⟶ Spec B := Proj.toSpecCoeff (R := B) (grade J2)
        let proj₀ : P₀ ⟶ Spec B₀ := Proj.toSpecCoeff (R := B₀) (grade (J2.map f))
        let j : P ⟶ G.obj := G.chart a
        ∀ (_hreg : ∀ i : ℕ, IsLeftRegular (Ideal.Quotient.mk (J2 ^ i) (cV.hom (uE t)))),
          ∃ (jCut : Spec B₀ ⟶ F)
            (hi : HomogeneousIdeal.irrelevant (grade (J2.map f)) ≤
              (HomogeneousIdeal.irrelevant (grade J2)).map Gr)
            (ℓ : P₀ ⟶ L.obj),
            IsPullback jCut (Spec.map qB) fCut inc ∧ IsOpenImmersion jCut ∧
            ℓ ≫ L.toTotal = Proj.map Gr hi ≫ j ∧
            ℓ ≫ L.toFirstZero = proj₀ ≫ jCut ∧
            IsPullback (Proj.map Gr hi) ℓ j L.toTotal ∧
            IsPullback proj₀ ℓ jCut L.toFirstZero := by
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut L
    a B inc cV J2 JB B₀ f qB Gr P P₀ proj proj₀ j hreg
  obtain ⟨jCut, hi, Htotal, Hsub, hjCut, Hlocal⟩ :=
    actual_original_second_rees_marked_cut_input_squares
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther a hreg
  let mp : P₀ ⟶ P := Proj.map Gr hi
  let bX : G.obj ⟶ X' := G.toFirst
  let ℓt : L.obj ⟶ G.obj := L.toTotal
  let ℓf : L.obj ⟶ F := L.toFirstZero
  have Hcut : IsPullback ℓt ℓf bX fCut := L.cartesian
  obtain ⟨ℓ, hG, hF, HtoTotal, HtoFirst⟩ :=
    physical_cut_chart_cube mp proj₀ proj (Spec.map qB)
      j inc bX jCut fCut ℓt ℓf Hlocal Htotal Hsub Hcut
  exact ⟨jCut, hi, ℓ, Hsub, hjCut, hG, hF, HtoTotal, HtoFirst⟩

end
end BiranII.OriginalSecondRelativeReesPhysicalCutMarkedComparison
