import BiranIIOriginalSecondCenterPhysicalParameterZeroMarks
import BiranIIOriginalFirstPhysicalSigmaGoodOpenCenter
import BiranIISecondCenterDisjointIdealBaseChange

/-! Whole original second-center ideal after the literal nonflat parameter cut.
The comparison is scheme-theoretic, with the same finite original roster. -/
namespace BiranII.OriginalSecondCenterPhysicalParameterZeroIdeal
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



local notation "good" => (originalFirstPhysicalSigmaRosterGoodOpen (π := π) (A := A) (v := v) (hv := hv)
    (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalCommonPrincipalParameterZero BiranII.OriginalPrincipalRatioGraph
open BiranII.OriginalPointedCoordinateGraph

open BiranII.OriginalSecondCenterPhysicalParameterZeroMarks
open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open BiranII.SecondCenterDisjointIdealBaseChange

local notation "Jcenter" => (originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := π)
  (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

theorem actual_original_second_center_global_ideal_after_parameter_zero
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (hE : E ≤ good t r M h0) :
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
    let J₂ : X'.IdealSheafData := Jcenter t r M E
    let qE : (Σ i, Marks i) → (E.toScheme ⟶ X') := q t r M E
    ∃ mZero : (Σ i, Marks i) → (Spec K ⟶ F),
      (∀ a, IsPullback (mZero a) sZero fCut (qE a) ∧
        mZero a ≫ fE = 𝟙 (Spec K) ∧ IsClosedImmersion (mZero a)) ∧
      J₂.comap fCut = ⨅ a, (mZero a).ker := by
  classical
  intro S X₀ pX X' pE C uE J K j g sZero sK F fCut fE J₂ qE
  have hRange : Pairwise (fun a b : Σ i, Marks i =>
      Disjoint (Set.range (qE a)) (Set.range (qE b))) :=
    actual_original_first_physical_sigma_good_open_mark_ranges
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E hE
  let L : (Σ i, Marks i) → X'.IdealSheafData := fun a => (qE a).ker
  have hSupp (a : Σ i, Marks i) : ((L a).support : Set ↥X') = Set.range (qE a) := by
    let _ : IsClosedImmersion (qE a) :=
      actual_original_first_physical_sigma_open_mark_closed
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E a
    change ((qE a).ker.support : Set ↥X') = Set.range (qE a)
    rw [Scheme.Hom.support_ker, (qE a).isClosedEmbedding.isClosed_range.closure_eq]
  have hd : Pairwise (fun a b : Σ i, Marks i =>
      Disjoint ((L a).support : Set ↥X') ((L b).support : Set ↥X')) := by
    intro a b hab
    rw [hSupp a, hSupp b]
    exact hRange hab
  have hMarks : ∀ a : Σ i, Marks i, ∃ z : Spec K ⟶ F,
      IsPullback z sZero fCut (qE a) ∧ z ≫ fE = 𝟙 (Spec K) ∧
        IsClosedImmersion z ∧ z.ker = (L a).comap fCut :=
    (actual_original_second_center_same_marks_over_parameter_zero
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E).2
  let mZero : (Σ i, Marks i) → (Spec K ⟶ F) := fun a => Classical.choose (hMarks a)
  have hm (a : Σ i, Marks i) :
      IsPullback (mZero a) sZero fCut (qE a) ∧ mZero a ≫ fE = 𝟙 (Spec K) ∧
        IsClosedImmersion (mZero a) ∧ (mZero a).ker = (L a).comap fCut :=
    Classical.choose_spec (hMarks a)
  refine ⟨mZero, fun a => ⟨(hm a).1, (hm a).2.1, (hm a).2.2.1⟩, ?_⟩
  change (⨅ a, L a : X'.IdealSheafData).comap fCut = ⨅ a, (mZero a).ker
  exact (disjoint_supported_ideal_iInf_comap L fCut hd).trans
    (congrArg (fun I' : (Σ i, Marks i) → F.IdealSheafData => ⨅ a, I' a)
      (funext fun a => (hm a).2.2.2.symm))

end
end BiranII.OriginalSecondCenterPhysicalParameterZeroIdeal
