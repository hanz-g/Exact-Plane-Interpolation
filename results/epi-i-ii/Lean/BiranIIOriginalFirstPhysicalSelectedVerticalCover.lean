import BiranIIOriginalSecondCenterPhysicalParameterZeroCover
import BiranIIOriginalFirstPhysicalSelectedVerticalForeignUnit

/-! The cover of each actual physical vertical E_i has only its own original labelled marked opens and the common open off second center. Unequal same-cluster marked overlaps are off center, with the actual base and inherited chart opens. -/
namespace BiranII.OriginalFirstPhysicalSelectedVerticalCover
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




open BiranII.OriginalFirstPhysicalSigmaGoodOpenCenter
open scoped BigOperators

local notation "Jcenter" => (originalFirstPhysicalSigmaGoodOpenCenterIdeal (π := π)
  (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalSecondCenterOwnAffinesCover BiranII.OriginalPrincipalRatioGraph
open BiranII.OriginalPointedCoordinateGraph
open BiranII.OriginalFirstPhysicalSelectedVerticalForeignUnit
open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian

theorem actual_original_vertical_label_covered_by_own_marked_opens_and_off_center
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] (i : ι) :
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
    let J₂ : X'.IdealSheafData := Jcenter t r M E
    let Off : X'.Opens := ⟨(J₂.support : Set ↥X')ᶜ, J₂.support.isClosed.isOpen_compl⟩
    let z₀ := parameterZero (k := k)
    let y := originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
      (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
    let c := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
    let m₀ := pullback.fst Pu z₀
    let L (j : ι) : X'.IdealSheafData := ((pullback.fst y (p j) ≫ m₀).ker).comap c
    let Ei : Scheme.{u} := (L i).subscheme
    let eᵢ : Ei ⟶ X' := (L i).subschemeι
    let qE : (Σ i, Marks i) → (E.toScheme ⟶ X') := q t r M E
    ∀ (V : (Σ i, Marks i) → X'.affineOpens)
      (_hOwn : ∀ a, (⊤ : E.toScheme.Opens) ≤ (qE a) ⁻¹ᵁ (V a).val)
      (_hOther : ∀ a b, b ≠ a → Disjoint ((V a).val : Set ↥X') (Set.range (qE b)))
      (_hCut : ∀ a, fCut.ker.comap (V a).val.ι = (L a.1).comap (V a).val.ι),
      let offᵢ : Ei.Opens := eᵢ ⁻¹ᵁ Off
      let W (a : Marks i) : Ei.Opens := eᵢ ⁻¹ᵁ (V ⟨i,a⟩).val
      offᵢ ⊔ (⨆ a, W a) = ⊤ ∧ ∀ a b, a ≠ b → W a ⊓ W b ≤ offᵢ := by
  intro S X₀ pX X' pE C uE J K j sZero F fCut J₂ Off z₀ y c m₀ L Ei eᵢ qE
    V hOwn hOther hCut offᵢ W
  obtain ⟨hCover,hOverlap⟩ := actual_original_second_center_own_affines_cover_and_offsupport_overlap
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E V hOwn hOther
  have notForeign (a : Σ i, Marks i) (hne : a.1 ≠ i) (x : ↥Ei) :
      eᵢ x ∉ (V a).val := by
    intro hx
    let w : ↥(V a).val.toScheme := ⟨eᵢ x,hx⟩
    have hs : eᵢ x ∈ ((L i).support : Set ↥X') := by
      have hz := eᵢ.range_subset_ker_support (show eᵢ x ∈ Set.range eᵢ from ⟨x,rfl⟩)
      change eᵢ x ∈ (((L i).subschemeι).ker.support : Set ↥X') at hz
      rw [Scheme.IdealSheafData.ker_subschemeι] at hz
      exact hz
    have hw : w ∈ (((L i).comap (V a).val.ι).support :
        Set ↥(V a).val.toScheme) := by
      rw [Scheme.IdealSheafData.support_comap]
      exact hs
    have hu : (L i).comap (V a).val.ι = ⊤ :=
      actual_original_first_physical_foreign_vertical_ideal_is_unit
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t E i a.1 hne (V a).val (hCut a)
    rw [hu, Scheme.IdealSheafData.support_top] at hw
    exact hw
  refine ⟨?_,?_⟩
  · apply le_antisymm le_top
    intro s _
    apply TopologicalSpace.Opens.mem_sup.mpr
    have hMem : eᵢ s ∈ Off ⊔ (⨆ a, (V a).val) := hCover.ge (Set.mem_univ _)
    rcases TopologicalSpace.Opens.mem_sup.mp hMem with ho | hm
    · exact Or.inl ho
    · obtain ⟨⟨b,a⟩,ha⟩ := TopologicalSpace.Opens.mem_iSup.mp hm
      by_cases hbi : b = i
      · subst b
        exact Or.inr (TopologicalSpace.Opens.mem_iSup.mpr ⟨a,ha⟩)
      · exact (notForeign ⟨b,a⟩ hbi s ha).elim
  · intro a b hne
    have hs : (⟨i,a⟩ : Σ j, Marks j) ≠ ⟨i,b⟩ :=
      fun e => hne (eq_of_heq (Sigma.mk.inj_iff.mp e).2)
    exact eᵢ.preimage_mono (hOverlap ⟨i,a⟩ ⟨i,b⟩ hs)

end
end BiranII.OriginalFirstPhysicalSelectedVerticalCover
