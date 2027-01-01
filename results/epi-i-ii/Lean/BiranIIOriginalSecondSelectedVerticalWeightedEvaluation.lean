import BiranIIOriginalSecondSelectedVerticalWeightedMarks
import BiranIINativeWeightedLineEvaluationGround

/-! The intrinsic centre of the actual vertical Rees atlas is exactly the same own original closed q_{ij} roster over the true K; foreign labels contribute the unit ideal. A finite disjoint-support product is used before pulling back the entire intersection. -/
namespace BiranII.OriginalSecondSelectedVerticalWeightedEvaluation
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

theorem actual_original_selected_vertical_weighted_evaluation
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (hGood : E ≤ originalFirstPhysicalSigmaRosterGoodOpen (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M h0)
    (i : ι) [DecidableEq (Σ j, Marks j)] (s : Finset (Σ j, Marks j))
    (weight : (Σ j, Marks j) → ℕ) :
    let _ : Finite (Marks i) := Finite.of_injective (fun a => (⟨i,a⟩ : Σ j, Marks j)) (by
      intro a b h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    let _ : Fintype (Marks i) := Fintype.ofFinite (Marks i)
    let FOwn : Finset (Marks i) := Finset.univ.filter (fun a =>
      (⟨i,a⟩ : Σ j, Marks j) ∈ s)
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
    let g : CommRingCat.of k ⟶ K :=
      ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of k) (Y := K)
        ((Ideal.Quotient.mk J).comp (uE.comp (algebraMap k R)))
    let sZero : Spec K ⟶ E.toScheme := Spec.map j ≫ E.toScheme.isoSpec.inv
    let _sK : Spec K ⟶ Spec (CommRingCat.of k) := Spec.map g
    let F : Scheme.{u} := pullback pE sZero
    let fCut : F ⟶ X' := pullback.fst pE sZero
    let fE : F ⟶ Spec K := pullback.snd pE sZero
    let z₀ := parameterZero (k := k)
    let y := originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
      (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
    let c := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
    let Jv (i : ι) : X'.IdealSheafData :=
      ((pullback.fst y (p i) ≫ pullback.fst Pu z₀).ker).comap c
    let qE (a : Σ i, Marks i) : E.toScheme ⟶ X' := q t r M E a
    let _J₂ : X'.IdealSheafData := originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := π)
      (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M E
    let eV : (Jv i).subscheme ⟶ X' := (Jv i).subschemeι
    ∀ (vE : (Jv i).subscheme ⟶ F) (_hV : vE ≫ fCut = eV)
      (V : (Σ j, Marks j) → X'.affineOpens)
      (_hOwn : ∀ a, (⊤ : E.toScheme.Opens) ≤ (qE a) ⁻¹ᵁ (V a).val)
      (_hCut : ∀ a, fCut.ker.comap (V a).val.ι = (Jv a.1).comap (V a).val.ι)
      (α : K ⟶ CommRingCat.of k),
    let rV := vE ≫ fE
    let ES := pullback rV (Spec.map α)
    let eS : ES ⟶ (Jv i).subscheme := pullback.fst rV (Spec.map α)
    let rS : ES ⟶ Spec (CommRingCat.of k) := pullback.snd rV (Spec.map α)
    let Jbase : X'.IdealSheafData := ∏ a ∈ s, (qE a).ker ^ weight a
    let Ksel := (Jbase.comap eV).comap eS
    let Ei : Scheme.{u} := pullback y (p i)
    let GP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
    let PPlane : Scheme.{u} := Proj GP
    ∀ (lE : (Jv i).subscheme ⟶ Ei) (eP : Ei ≅ PPlane) (degree : ℕ),
      let w := (eS ≫ lE) ≫ eP.hom
      ∀ (_hGround : w ≫ Proj.toSpecCoeff (R := k) GP = rS),
      let Q := (Scheme.Modules.pullback w).obj (Proj.twistingSheaf GP (degree : ℤ))
      ∃ (mZero : ∀ _a : Σ j, Marks j, Spec K ⟶ F) (mOwn : Marks i → (Spec K ⟶ (Jv i).subscheme))
        (mSel : Marks i → (Spec (CommRingCat.of k) ⟶ ES)),
        (∀ a, IsPullback (mZero a) sZero fCut (qE a) ∧ mZero a ≫ fE = 𝟙 (Spec K) ∧
          IsClosedImmersion (mZero a)) ∧
        (∀ a, mOwn a ≫ vE = mZero ⟨i,a⟩ ∧ mOwn a ≫ (vE ≫ fE) = 𝟙 (Spec K) ∧
          IsClosedImmersion (mOwn a)) ∧
        (∀ a, IsPullback (mSel a) (Spec.map α) eS (mOwn a) ∧
          mSel a ≫ rS = 𝟙 (Spec (CommRingCat.of k)) ∧ IsClosedImmersion (mSel a) ∧
          (mSel a).ker = (mOwn a).ker.comap eS) ∧
        Pairwise (fun a b : Marks i => Disjoint (((mSel a).ker).support : Set ↥ES)
          (((mSel b).ker).support : Set ↥ES)) ∧
        Ksel = (∏ a ∈ FOwn, (mSel a).ker ^ weight ⟨i,a⟩) ∧
        w ≫ Proj.toSpecCoeff (R := k) GP = rS ∧ HasNativeCofinalFrames Q ∧
        NativeWeightedEvalGroundComparison rS FOwn (fun a => (mSel a).ker)
          (fun a => weight ⟨i,a⟩) Ksel Q := by
  intro finiteMarks fintypeMarks FOwn S X₀ pX X' pE C uE J K j g sZero sK F fCut fE z₀ y c Jv qE J₂ eV vE hvE V hOwn hCut
    α rV ES eS rS Jbase Ksel
  let _ : Finite (Marks i) := finiteMarks
  let _ : Fintype (Marks i) := fintypeMarks
  obtain ⟨mZero,mOwn,mSel,hZero,hOwnMark,hSel,hD,hK⟩ :=
    actual_original_selected_vertical_weighted_ideal_is_own_closed_marks
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E hGood i s weight vE hvE V hOwn hCut α
  intro Ei GP PPlane lE eP degree w hGround Q
  let xs : Option (Fin 2) → MvPolynomial (Option (Fin 2)) k := MvPolynomial.X
  have hx (a : Option (Fin 2)) : xs a ∈ GP 1 := MvPolynomial.X_mem_homogeneousSubmodule a
  have hCover : (⨆ a, Proj.basicOpen GP (xs a)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top GP xs (MvPolynomial.irrelevant_eq_span_X (Option (Fin 2)) k).le
  have hT : HasNativeCofinalFrames (Proj.twistingSheaf GP (degree : ℤ)) :=
    proj_hasNativeCofinalFrames xs hx hCover (degree : ℤ)
  have hQ : HasNativeCofinalFrames Q := pullback_hasNativeCofinalFrames w _ hT
  exact ⟨mZero,mOwn,mSel,hZero,hOwnMark,hSel,hD,hK,hGround,hQ,
    actual_native_finite_weighted_eval_ground_comparison rS FOwn (fun a => (mSel a).ker)
      (fun a => weight ⟨i,a⟩) Ksel hK hD Q hQ⟩

end
end BiranII.OriginalSecondSelectedVerticalWeightedEvaluation
