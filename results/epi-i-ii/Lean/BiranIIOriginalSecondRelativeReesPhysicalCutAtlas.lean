import BiranIIOriginalSecondRelativeReesPhysicalCutMarkedChart
import BiranIIOriginalSecondRelativeReesPhysicalCutOffChart
import BiranIIOriginalSecondCenterPhysicalParameterZeroCover
import BiranIISecondReesPhysicalCutCoverCore
import Mathlib.Tactic.Choose

/-! The canonical closed fiber of the original globally glued Rees
has the actual cut Rees charts of the original marked Zariski atlas
and the pullback of its original off-support chart. -/
namespace BiranII.OriginalSecondRelativeReesPhysicalCutAtlas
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

theorem actual_original_second_rees_physical_cut_marked_off_atlas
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
      let U₀ : (Σ i, Marks i) → F.Opens := fun a => fCut ⁻¹ᵁ U a
      let W₀ : F.Opens := fCut ⁻¹ᵁ W
      let B : (Σ i, Marks i) → CommRingCat.{u} := fun a => Γ(X', U a)
      let inc : ∀ a, Spec (B a) ⟶ X' :=
        fun a => (show IsAffineOpen (U a) from (V a).property).fromSpec
      let cV : ∀ a, C ⟶ B a := fun a => originalSecondOwnAffineBaseCoeff (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t E (V a)
      let J2 : ∀ a, Ideal (B a) := fun a => originalFirstPhysicalSecondAffineIdeal
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M E (V a)
      let τV : ∀ a, B a := fun a => (cV a).hom (uE t)
      let JB : ∀ a, Ideal (B a) := fun a => Ideal.span ({τV a} : Set (B a))
      let B₀ : (Σ i, Marks i) → CommRingCat.{u} := fun a => CommRingCat.of (B a ⧸ JB a)
      let f : ∀ a, B a →+* B₀ a := fun a => Ideal.Quotient.mk (JB a)
      let qB : ∀ a, B a ⟶ B₀ a := fun a =>
        ConcreteCategory.ofHom (C := CommRingCat) (X := B a) (Y := B₀ a) (f a)
      let Gr : ∀ a, grade (J2 a) →+*ᵍ grade ((J2 a).map (f a)) := fun a =>
        actualOriginalSecondOwnAffineReesParameterCutGraded (π := π)
          (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) t r M E (V a)
      let P₀ : (Σ i, Marks i) → Scheme.{u} := fun a => Proj (grade ((J2 a).map (f a)))
      let proj₀ : ∀ a, P₀ a ⟶ Spec (B₀ a) :=
        fun a => Proj.toSpecCoeff (R := B₀ a) (grade ((J2 a).map (f a)))
      ∀ (_hReg : ∀ (a : Σ i, Marks i) (n : ℕ),
        IsLeftRegular (Ideal.Quotient.mk ((J2 a) ^ n) (τV a))),
        ∃ (jCut : ∀ a, Spec (B₀ a) ⟶ F)
          (hi : ∀ a, HomogeneousIdeal.irrelevant (grade ((J2 a).map (f a))) ≤
            (HomogeneousIdeal.irrelevant (grade (J2 a))).map (Gr a))
          (ℓ : ∀ a, P₀ a ⟶ L.obj) (off : W₀.toScheme ⟶ L.obj),
          (∀ a, IsPullback (jCut a) (Spec.map (qB a)) fCut (inc a) ∧
            Set.range (jCut a) = (U₀ a : Set ↥F) ∧
            ℓ a ≫ L.toTotal = Proj.map (Gr a) (hi a) ≫ G.chart a ∧
            IsPullback (proj₀ a) (ℓ a) (jCut a) L.toFirstZero) ∧
          off ≫ L.toTotal = (fCut ∣_ W) ≫ G.offChart ∧
          IsPullback (𝟙 W₀.toScheme) off W₀.ι L.toFirstZero ∧
          ∃ (Q : Scheme.OpenCover.{max w w'} L.obj) (e : Option (Σ i, Marks i) ≃ Q.I₀),
            (∀ a, ∃ i : P₀ a ≅ Q.X (e (some a)), i.hom ≫ Q.f (e (some a)) = ℓ a) ∧
            ∃ i : W₀.toScheme ≅ Q.X (e none), i.hom ≫ Q.f (e none) = off := by
  intro S X₀ pX X' V U W D qE hOwn hOther G pE C uE JC K jC sZero F fCut L
    U₀ W₀ B inc cV J2 τV JB B₀ f qB Gr P₀ proj₀ hReg
  classical
  have hMarked : ∀ a, ∃ (jCut : Spec (B₀ a) ⟶ F)
      (hi : HomogeneousIdeal.irrelevant (grade ((J2 a).map (f a))) ≤
        (HomogeneousIdeal.irrelevant (grade (J2 a))).map (Gr a)) (ℓ : P₀ a ⟶ L.obj),
      IsPullback (jCut) (Spec.map (qB a)) fCut (inc a) ∧ IsOpenImmersion jCut ∧
      ℓ ≫ L.toTotal = Proj.map (Gr a) hi ≫ G.chart a ∧
      ℓ ≫ L.toFirstZero = proj₀ a ≫ jCut ∧
      IsPullback (Proj.map (Gr a) hi) ℓ (G.chart a) L.toTotal ∧
      IsPullback (proj₀ a) ℓ jCut L.toFirstZero ∧ IsOpenImmersion ℓ := by
    intro a
    exact actual_original_second_rees_marked_chart_on_its_physical_cut
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther a (hReg a)
  choose jCut hi ℓ Hsub _hjCut hG _hF _HT HtoFirst hOpen using hMarked
  obtain ⟨off, hOffTotal, _hOffF, _HOffTotal, HOff, hOff⟩ :=
    actual_original_second_rees_off_chart_on_its_physical_cut
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
  have hRange (a : Σ i, Marks i) : Set.range (jCut a) = (U₀ a : Set ↥F) := by
    let hAff : IsAffineOpen (U a) := (V a).property
    calc
      Set.range (jCut a) = fCut ⁻¹' Set.range (inc a) := physical_cut_chart_range (Hsub a)
      _ = fCut ⁻¹' (U a : Set ↥X') :=
        congrArg (fun T : Set ↥X' => fCut ⁻¹' T) hAff.range_fromSpec
      _ = (U₀ a : Set ↥F) := rfl
  obtain ⟨hW, hCoverF, _hInter⟩ := actual_original_second_center_own_affines_cover_over_parameter_zero
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
  have hCover : W₀ ⊔ (⨆ a, U₀ a) = ⊤ :=
    (congrArg (fun T : F.Opens => T ⊔ (⨆ a, U₀ a)) hW).trans hCoverF
  let Q := actual_rees_physical_cut_open_cover L.toFirstZero U₀ W₀ hCover
    jCut proj₀ ℓ off hRange HtoFirst HOff hOpen hOff
  refine ⟨jCut, hi, ℓ, off, fun a => ⟨Hsub a, hRange a, hG a, HtoFirst a⟩,
    hOffTotal, HOff, Q, Equiv.refl _, ?_, ?_⟩
  · intro a
    exact ⟨Iso.refl _, Category.id_comp _⟩
  · exact ⟨Iso.refl _, Category.id_comp _⟩

end
end BiranII.OriginalSecondRelativeReesPhysicalCutAtlas
