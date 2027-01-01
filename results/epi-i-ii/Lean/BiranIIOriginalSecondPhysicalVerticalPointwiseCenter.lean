import BiranIIOriginalSecondPhysicalVerticalOwnMark
import BiranIIOriginalFirstPhysicalSelectedVerticalForeignUnit
import BiranIIOriginalSecondCenterPhysicalParameterZeroIdeal

/-! The intrinsic centre of the actual vertical Rees atlas is exactly the same own original closed q_{ij} roster over the true K; foreign labels contribute the unit ideal. A finite disjoint-support product is used before pulling back the entire intersection. -/
namespace BiranII.OriginalSecondPhysicalVerticalPointwiseCenter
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




open BiranII.OriginalCommonPrincipalParameterZero BiranII.OriginalPrincipalRatioGraph
open BiranII.OriginalPointedCoordinateGraph

private theorem iInf_sigma_own_of_foreign_top
    {ι₀ : Type*} {Marks₀ : ι₀ → Type*} {L₀ : Type*} [CompleteLattice L₀]
    (i₀ : ι₀) (family : (Σ j, Marks₀ j) → L₀)
    (hForeign : ∀ a, a.1 ≠ i₀ → family a = ⊤) :
    (⨅ a, family a) = ⨅ a : Marks₀ i₀, family ⟨i₀,a⟩ := by
  apply le_antisymm
  · apply le_iInf
    intro a
    exact iInf_le family ⟨i₀,a⟩
  · apply le_iInf
    intro a
    obtain ⟨j, b⟩ := a
    by_cases hj : j = i₀
    · subst j
      exact iInf_le (fun x : Marks₀ i₀ => family ⟨i₀,x⟩) b
    · rw [hForeign ⟨j,b⟩ hj]
      exact le_top

theorem actual_original_physical_vertical_center_is_pointwise_own_closed_roster
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme]
    (hGood : E ≤ originalFirstPhysicalSigmaRosterGoodOpen (π := π) (A := A) (v := v) (hv := hv)
      (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M h0)
    (i : ι) :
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
    let J₂ : X'.IdealSheafData := originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := π)
      (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M E
    let eV : (Jv i).subscheme ⟶ X' := (Jv i).subschemeι
    ∀ (vE : (Jv i).subscheme ⟶ F) (_hV : vE ≫ fCut = eV)
      (V : (Σ j, Marks j) → X'.affineOpens)
      (_hOwn : ∀ a, (⊤ : E.toScheme.Opens) ≤ (qE a) ⁻¹ᵁ (V a).val)
      (_hCut : ∀ a, fCut.ker.comap (V a).val.ι = (Jv a.1).comap (V a).val.ι),
      ∃ (mZero : ∀ _a : Σ j, Marks j, Spec K ⟶ F) (mOwn : Marks i → (Spec K ⟶ (Jv i).subscheme)),
        (∀ a, IsPullback (mZero a) sZero fCut (qE a) ∧ mZero a ≫ fE = 𝟙 (Spec K) ∧
          IsClosedImmersion (mZero a)) ∧
        (∀ a, mOwn a ≫ vE = mZero ⟨i,a⟩ ∧ mOwn a ≫ (vE ≫ fE) = 𝟙 (Spec K) ∧
          IsClosedImmersion (mOwn a)) ∧
        (J₂.comap eV = ⨅ a, (mOwn a).ker) ∧
        (∀ a : Marks i, ((qE ⟨i,a⟩).ker).comap eV = (mOwn a).ker) ∧
        (∀ a : Σ j, Marks j, a.1 ≠ i → ((qE a).ker).comap eV = ⊤) := by
  classical
  intro S X₀ pX X' pE C uE J K j g sZero sK F fCut fE z₀ y c Jv qE J₂ eV vE hvE V hOwn hCut
  have hAll : ∀ a : Σ j, Marks j, ∃ w : Spec K ⟶ F,
      IsPullback w sZero fCut (qE a) ∧ w ≫ fE = 𝟙 (Spec K) ∧
      IsClosedImmersion w ∧ w.ker = (qE a).ker.comap fCut :=
    (actual_original_second_center_same_marks_over_parameter_zero
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E).2
  choose mZero hSquare hGround hClosed hKer using hAll
  have hMine (a : Marks i) : ∃ ownMark : Spec K ⟶ (Jv i).subscheme,
      ownMark ≫ vE = mZero ⟨i,a⟩ ∧ ownMark ≫ (vE ≫ fE) = 𝟙 (Spec K) ∧
      IsClosedImmersion ownMark ∧ ownMark.ker = (mZero ⟨i,a⟩).ker.comap vE := by
    obtain ⟨ownMark,hm,hs,_,hc,hk⟩ :=
      actual_original_second_parameter_zero_mark_factors_own_vertical_label
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E ⟨i,a⟩ (V ⟨i,a⟩).val
        (mZero ⟨i,a⟩) vE (hOwn ⟨i,a⟩) (hSquare ⟨i,a⟩) (hGround ⟨i,a⟩)
        (hClosed ⟨i,a⟩) hvE (hCut ⟨i,a⟩)
    exact ⟨ownMark,hm,hs,hc,hk⟩
  choose mOwn hFactor hCoeff hOwnClosed hOwnKer using hMine
  let L (a : Σ j, Marks j) : X'.IdealSheafData := (qE a).ker
  have hsupp (a : Σ j, Marks j) : ((L a).support : Set ↥X') = Set.range (qE a) := by
    let _ : IsClosedImmersion (qE a) :=
      actual_original_first_physical_sigma_open_mark_closed
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E a
    change ((qE a).ker.support : Set ↥X') = Set.range (qE a)
    rw [Scheme.Hom.support_ker, (qE a).isClosedEmbedding.isClosed_range.closure_eq]
  have hDisj : Pairwise fun a b => Disjoint ((L a).support : Set ↥X') ((L b).support : Set ↥X') := by
    intro a b hab
    rw [hsupp a, hsupp b]
    exact actual_original_first_physical_sigma_good_open_mark_ranges
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E hGood hab
  have hForeign (a : Σ j, Marks j) (ha : a.1 ≠ i) : (L a).comap eV = ⊤ := by
    apply (Scheme.IdealSheafData.support_eq_bot_iff ((L a).comap eV)).mp
    apply le_antisymm ?_ bot_le
    intro x hx
    rw [Scheme.IdealSheafData.support_comap] at hx
    change eV x ∈ ((L a).support : Set ↥X') at hx
    have hx' : eV x ∈ Set.range (qE a) :=
      (congrArg (fun T : Set ↥X' => eV x ∈ T) (hsupp a)).mp hx
    obtain ⟨z,hz⟩ := hx'
    have hV : eV x ∈ (V a).val :=
      (congrArg (fun w : ↥X' => w ∈ (V a).val) hz).mp
        (hOwn a (TopologicalSpace.Opens.mem_top z))
    let w : ↥(V a).val.toScheme := ⟨eV x,hV⟩
    have he : eV x ∈ ((Jv i).support : Set ↥X') := by
      have hx' := eV.range_subset_ker_support (show eV x ∈ Set.range eV from ⟨x,rfl⟩)
      change eV x ∈ ((Jv i).subschemeι.ker.support : Set ↥X') at hx'
      rw [Scheme.IdealSheafData.ker_subschemeι] at hx'
      exact hx'
    have hw : w ∈ (((Jv i).comap (V a).val.ι).support : Set ↥(V a).val.toScheme) := by
      rw [Scheme.IdealSheafData.support_comap]
      exact he
    have hu := actual_original_first_physical_foreign_vertical_ideal_is_unit
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t E i a.1 ha (V a).val (hCut a)
    rw [hu, Scheme.IdealSheafData.support_top] at hw
    exact hw.elim
  have hOwnIdeal (a : Marks i) : (L ⟨i,a⟩).comap eV = (mOwn a).ker := by
    change ((qE ⟨i,a⟩).ker).comap eV = _
    rw [← hvE, Scheme.IdealSheafData.comap_comp, ← hKer ⟨i,a⟩]
    exact (hOwnKer a).symm
  let Lvert (a : Σ j, Marks j) : (Jv i).subscheme.IdealSheafData := (L a).comap eV
  have hFin : (⨅ a, Lvert a) = ⨅ a : Marks i, Lvert ⟨i,a⟩ :=
    iInf_sigma_own_of_foreign_top i Lvert hForeign
  have hCenter : J₂.comap eV = ⨅ a, Lvert a := by
    change (⨅ a, L a : X'.IdealSheafData).comap eV = _
    exact disjoint_supported_ideal_iInf_comap L eV hDisj
  have hRead : (⨅ a : Marks i, Lvert ⟨i,a⟩) = ⨅ a : Marks i, (mOwn a).ker :=
    congrArg (fun P : Marks i → (Jv i).subscheme.IdealSheafData => ⨅ a, P a)
      (funext hOwnIdeal)
  exact ⟨mZero,mOwn,fun a => ⟨hSquare a,hGround a,hClosed a⟩,
    fun a => ⟨hFactor a,hCoeff a,hOwnClosed a⟩,hCenter.trans (hFin.trans hRead),hOwnIdeal,hForeign⟩

end
end BiranII.OriginalSecondPhysicalVerticalPointwiseCenter
