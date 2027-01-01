import BiranIIOriginalSecondSelectedVerticalMarkAmbient
import BiranIIOriginalEntryCanonicalMarkedDirection
import BiranIIOriginalTauFirstPointEvaluation

/-! The intrinsic centre of the actual vertical Rees atlas is exactly the same own original closed q_{ij} roster over the true K; foreign labels contribute the unit ideal. A finite disjoint-support product is used before pulling back the entire intersection. -/
namespace BiranII.OriginalSecondSelectedVerticalCanonicalMarkDirection
open BiranII.NativeSelectedClosedMarkedScalar BiranII.NativeWeightedOwnMarkReindex
open BiranII.OriginalSecondPhysicalVerticalOwnMark BiranII.OriginalFirstPhysicalSelectedVerticalForeignUnit
open BiranII.SecondCenterDisjointIdealBaseChange BiranII.OriginalSecondCenterPhysicalParameterZeroMarks
open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open BiranII.OriginalFirstPhysicalVerticalLabel BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
open BiranII.OriginalGluedSelectedZeroFiberMark
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open BiranII.NativeWeightedLineEvaluationGround BiranII.OriginalSecondSelectedVerticalWeightedMarks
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




open BiranII.OriginalCommonPrincipalParameterZero BiranII.OriginalPrincipalRatioGraph
open BiranII.OriginalPointedCoordinateGraph


open BiranII.NativeSelectedMarkAmbientRectangle BiranII.OriginalFirstCenterChartRees
open BiranII.OriginalFirstGluedGraphArrow BiranII.OriginalFirstCenterRelativeGlued


open BiranII.OriginalSecondSelectedVerticalMarkAmbient
open BiranII.OriginalEntryCanonicalPlaneResidueRatio BiranII.OriginalEntryCanonicalMarkedDirection BiranII.OriginalFirstPlaneCoordinateWitness
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalTauFirstPointEvaluation
open BiranII.OriginalTauFirstPlaneLabels EPIPaperI.CriticalProjectiveX0WeightFrame
local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))

theorem actual_original_selected_vertical_canonical_mark_direction
    (t : R) (r : R →+* k) (M : ∀ j, Marks j → Entry j t r)
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (i : ι) (a : Marks i)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun j : Fin 2 => coord (MvPolynomial.X j)))
    :
    let dir := originalEntryResidueDirection
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i t r (M i a) coord hKer
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let X' : Scheme.{u} := pullback pX E.ι
    let pE : X' ⟶ E.toScheme := pullback.snd pX E.ι
    let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
    let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
    let J : Ideal C := Ideal.span ({uE t} : Set C)
    let K : CommRingCat.{u} := CommRingCat.of (C ⧸ J)
    let j : C ⟶ K :=
      ConcreteCategory.ofHom (C := CommRingCat) (X := C) (Y := K) (Ideal.Quotient.mk J)
    let sZero : Spec K ⟶ E.toScheme := Spec.map j ≫ E.toScheme.isoSpec.inv
    let F : Scheme.{u} := pullback pE sZero
    let fCut : F ⟶ X' := pullback.fst pE sZero
    let fE : F ⟶ Spec K := pullback.snd pE sZero
    let z₀ := parameterZero (k := k)
    let y := originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
      (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
    let c := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
    let Ei : Scheme.{u} := pullback y (p i)
    let Eabs : Ei ⟶ _ := pullback.fst y (p i) ≫ pullback.fst Pu z₀
    let Jv : X'.IdealSheafData := Eabs.ker.comap c
    let eV : Jv.subscheme ⟶ X' := Jv.subschemeι
    let qE : E.toScheme ⟶ X' := q t r M E ⟨i,a⟩
    ∀ (vE : Jv.subscheme ⟶ F) (_hV : vE ≫ fCut = eV)
      (α : K ⟶ CommRingCat.of k)
      (_hPoint : Spec.map α ≫ (sZero ≫ E.ι) = Spec.map (CommRingCat.ofHom r)),
    let rV := vE ≫ fE
    let ES := pullback rV (Spec.map α)
    let eS : ES ⟶ Jv.subscheme := pullback.fst rV (Spec.map α)
    ∀ (lE : Jv.subscheme ⟶ Ei)
      (_hAmbient : (eS ≫ lE) ≫ Eabs = (eS ≫ eV) ≫ c)
      (mZero : Spec K ⟶ F) (_hZero : IsPullback mZero sZero fCut qE)
      (mOwn : Spec K ⟶ Jv.subscheme) (_hOwn : mOwn ≫ vE = mZero)
      (mSel : Spec (CommRingCat.of k) ⟶ ES) (_hSel : IsPullback mSel (Spec.map α) eS mOwn)
      (eP : Ei ≅ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)),
      OriginalFirstPlaneCoordinates
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) i coord hKer eP →
      let w := (eS ≫ lE) ≫ eP.hom
      mSel ≫ (w ≫ (tauFirstPlaneIso k).hom) =
        Spec.map (CommRingCat.ofHom (MvPolynomial.eval dir)) ≫ xZeroParameterization k := by
  intro dir S X₀ pX X' pE C uE J K j sZero F fCut fE z₀ y c Ei Eabs Jv eV qE
    vE hV α hPoint rV ES eS lE hAmbient mZero hZero mOwn hOwn mSel hSel eP hCanon w
  have hSame := actual_original_selected_vertical_mark_ambient_graph
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M E i a
    vE hV α hPoint lE hAmbient mZero hZero mOwn hOwn mSel hSel
  have hAxes := actual_original_entry_residue_direction_ratio
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i t r (M i a) coord hKer
  obtain ⟨φ,hMark,hRatio,hScalar⟩ := actual_original_entry_canonical_plane_residue_ratio
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
    i t r (M i a) coord hKer dir hAxes eP hCanon (mSel ≫ (eS ≫ lE)) hSame
  have h := actual_tau_first_point_scheme k ((mSel ≫ (eS ≫ lE)) ≫ eP.hom) φ dir hMark hRatio hScalar
  simpa only [w,Category.assoc] using h

end
end BiranII.OriginalSecondSelectedVerticalCanonicalMarkDirection
