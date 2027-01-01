import BiranIIOriginalFirstReesAwayParameterBaseChange
import BiranIIWeightedHorizontalComplement
/-! All genuine original first exceptional weights become unit on the
same true fraction fibre. This uses the actual original center support
and actual parameter, including the empty original roster. -/
namespace BiranII.OriginalFirstGenericVerticalIdealUnit
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstGluedStandardReesChart
open BiranII.OriginalPointedCoordinateGraph reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Xb" => (pullback π (originalParameterProjection k))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "τX" => (pullback.snd π (originalParameterProjection k))


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalFirstCenterRelativeSourceDiagram




open BiranII.OriginalFiniteSurfaceCenterSupport
open BiranII.WeightedHorizontalComplement Scheme.IdealSheafData
local notation "m" i:arg => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i)
theorem actual_original_first_vertical_ideal_unit_away_parameter
    {T : Scheme.{u}} (f : T ⟶ Zb)
    (hAway : Disjoint (Set.range (f ≫ Pu)) (Set.range z₀))
    (s : Finset ι) (n : ι → ℕ) :
    (∏ i ∈ s, (((m i).ker).comap proj) ^ n i).comap f = ⊤ := by
  classical
  let g : T ⟶ Xb := f ≫ proj
  have hg : Disjoint (Set.range (g ≫ τX)) (Set.range z₀) := by
    change Disjoint (Set.range ((f ≫ proj) ≫ τX)) (Set.range z₀)
    rw [Category.assoc]
    exact hAway
  let K : (Xb).IdealSheafData := ∏ i ∈ s, (m i).ker ^ n i
  have hK : K.comap g = ⊤ := by
    by_cases hne : Nonempty ι
    · let _ : Nonempty ι := hne
      have hCtr : (I.support : Set ↥(Xb)) = ⋃ i, Set.range (m i) :=
        actual_original_finite_surface_center_support (π := π) (p := p) (hbase := hbase) I hI
      have hOff : g ⁻¹ᵁ I.support.compl = ⊤ := by
        apply top_unique
        intro x _
        change g x ∉ I.support
        intro hx
        change g x ∈ (I.support : Set ↥(Xb)) at hx
        rw [hCtr] at hx
        obtain ⟨i,z,hz⟩ := Set.mem_iUnion.mp hx
        have hMark : m i ≫ τX = z₀ := pullback.lift_snd _ _ _
        have he : z₀ z = (g ≫ τX) x := by
          rw [← hMark,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hz]
        exact Set.disjoint_left.mp hg ⟨x,rfl⟩ ⟨z,he⟩
      refine original_weighted_ideals_on_center_complement (fun i => (m i).ker) s n g ?_
      rw [← hI]
      exact hOff
    · let _ : IsEmpty ι := not_nonempty_iff.mp hne
      have hs : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i => isEmptyElim i
      change (∏ i ∈ s, (m i).ker ^ n i).comap g = ⊤
      rw [hs,Finset.prod_empty,Scheme.IdealSheafData.one_eq_top,comap_top]
  have hKV : (∏ i ∈ s, (((m i).ker).comap proj) ^ n i) = K.comap proj := by
    change _ = (∏ i ∈ s, (m i).ker ^ n i).comap proj
    rw [comap_prod]
    simp only [comap_pow]
  rw [hKV,← comap_comp]
  exact hK
end
end BiranII.OriginalFirstGenericVerticalIdealUnit
