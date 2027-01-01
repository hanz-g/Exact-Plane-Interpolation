import BiranIIOriginalFirstPhysicalSigmaGoodOpenCenter
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.RingTheory.Ideal.Operations

/-! The same original second-center ideal and the cover by actual own-mark
affines together with its support complement. Distinct own affines meet off
the ideal support and are thereby available for the genuine Rees gluing. -/
namespace BiranII.OriginalSecondCenterOwnAffinesCover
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

private theorem mem_finset_product_support
    {X : Scheme.{u}} {κ : Type w} (L : κ → X.IdealSheafData)
    (s : Finset κ) (x : X) :
    x ∈ ((s.prod L).support : Set ↥X) ↔ ∃ a ∈ s, x ∈ ((L a).support : Set ↥X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup,
      Set.mem_union, ih]
    constructor
    · rintro (h | ⟨b, hb, h⟩)
      · exact ⟨a, Finset.mem_insert_self a s, h⟩
      · exact ⟨b, Finset.mem_insert_of_mem hb, h⟩
    · rintro ⟨b, hb, h⟩
      rcases Finset.mem_insert.mp hb with hba | hbs
      · subst b
        exact Or.inl h
      · exact Or.inr ⟨b, hbs, h⟩

private theorem finite_support_iInf
    {X : Scheme.{u}} {κ : Type w} [Finite κ] (K : κ → X.IdealSheafData) :
    (((⨅ a, K a : X.IdealSheafData).support) : Set ↥X) =
      ⋃ a, ((K a).support : Set ↥X) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  have hprod : (Finset.univ.prod K) ≤ ⨅ a, K a := by
    refine le_iInf ?_
    intro a U
    let e : X.IdealSheafData →* Ideal Γ(X, U.val) :=
      { toFun := fun L => L.ideal U
        map_one' := by
          change (⊤ : X.IdealSheafData).ideal U = (1 : Ideal Γ(X, U.val))
          exact (Ideal.one_eq_top (R := Γ(X, U.val))).symm
        map_mul' := fun _ _ => rfl }
    change e (Finset.univ.prod K) ≤ e (K a)
    rw [map_prod]
    exact (Ideal.prod_le_inf (s := Finset.univ) (f := fun b => e (K b))).trans
      (Finset.inf_le (Finset.mem_univ a))
  ext x
  constructor
  · intro hx
    have hx' : x ∈ ((Finset.univ.prod K).support : Set ↥X) :=
      (Scheme.IdealSheafData.support_antitone hprod) hx
    obtain ⟨a, _, ha⟩ := (mem_finset_product_support K Finset.univ x).mp hx'
    exact Set.mem_iUnion.mpr ⟨a, ha⟩
  · intro hx
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
    exact (Scheme.IdealSheafData.support_antitone (iInf_le K a)) ha

theorem actual_original_second_center_support_equals_mark_ranges
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t =
      BiranII.OriginalPointedCoordinateGraph.parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let X' : Scheme.{u} := pullback pX E.ι
    let J₂ : X'.IdealSheafData := Jcenter t r M E
    let qE : (Σ i, Marks i) → (E.toScheme ⟶ X') := q t r M E
    (J₂.support : Set ↥X') = ⋃ a, Set.range (qE a) := by
  intro S X₀ pX X' J₂ qE
  let K : (Σ i, Marks i) → X'.IdealSheafData := fun a => (qE a).ker
  have hK (a : Σ i, Marks i) : ((K a).support : Set ↥X') = Set.range (qE a) := by
    let _ : IsClosedImmersion (qE a) :=
      actual_original_first_physical_sigma_open_mark_closed
        (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E a
    change ((qE a).ker.support : Set ↥X') = Set.range (qE a)
    rw [Scheme.Hom.support_ker, (qE a).isClosedEmbedding.isClosed_range.closure_eq]
  change (((⨅ a, K a : X'.IdealSheafData).support) : Set ↥X') = ⋃ a, Set.range (qE a)
  calc
    _ = ⋃ a, ((K a).support : Set ↥X') := finite_support_iInf K
    _ = ⋃ a, Set.range (qE a) := by simp only [hK]

theorem actual_original_second_center_own_affines_cover_and_offsupport_overlap
    [Finite (Σ i, Marks i)] [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t =
      BiranII.OriginalPointedCoordinateGraph.parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let X' : Scheme.{u} := pullback pX E.ι
    let J₂ : X'.IdealSheafData := Jcenter t r M E
    let qE : (Σ i, Marks i) → (E.toScheme ⟶ X') := q t r M E
    let Off : X'.Opens := ⟨(J₂.support : Set ↥X')ᶜ, J₂.support.isClosed.isOpen_compl⟩
    ∀ (V : (Σ i, Marks i) → X'.affineOpens)
      (_hOwn : ∀ a, (⊤ : E.toScheme.Opens) ≤ (qE a) ⁻¹ᵁ (V a).val)
      (_hOther : ∀ a b, b ≠ a → Disjoint ((V a).val : Set ↥X') (Set.range (qE b))),
      (Off ⊔ (⨆ a, (V a).val) = ⊤) ∧
        ∀ a b, a ≠ b → (V a).val ⊓ (V b).val ≤ Off := by
  intro S X₀ pX X' J₂ qE Off V hOwn hOther
  have hSupport : (J₂.support : Set ↥X') = ⋃ a, Set.range (qE a) :=
    actual_original_second_center_support_equals_mark_ranges
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E
  constructor
  · apply le_antisymm le_top
    intro x _
    apply TopologicalSpace.Opens.mem_sup.mpr
    by_cases hx : x ∈ (J₂.support : Set ↥X')
    · right
      have hx' : x ∈ ⋃ a, Set.range (qE a) := hSupport ▸ hx
      obtain ⟨a, y, hy⟩ := Set.mem_iUnion.mp hx'
      have hmark : qE a y ∈ (V a).val :=
        hOwn a (show y ∈ (⊤ : E.toScheme.Opens) from by simp)
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a, hy ▸ hmark⟩
    · exact Or.inl hx
  · intro a b hab x hx
    change x ∈ (V a).val ∧ x ∈ (V b).val at hx
    change x ∉ (J₂.support : Set ↥X')
    intro h
    have h' : x ∈ ⋃ aMark, Set.range (qE aMark) := hSupport ▸ h
    obtain ⟨aMark, hm⟩ := Set.mem_iUnion.mp h'
    by_cases hma : aMark = a
    · subst aMark
      exact Set.disjoint_left.mp (hOther b a hab) hx.2 hm
    · exact Set.disjoint_left.mp (hOther a aMark hma) hx.1 hm

end
end BiranII.OriginalSecondCenterOwnAffinesCover
