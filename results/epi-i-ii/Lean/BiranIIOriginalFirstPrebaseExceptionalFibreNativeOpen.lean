import BiranIIOriginalFirstPrebaseExceptionalFibre

/-! The original native charts land in the very same labelled
exceptional fibre, with both scalar and native-chart projections. -/
namespace BiranII.OriginalFirstPrebaseExceptionalFibreNativeOpen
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

local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "Gri" i:arg => (grade (Jb i))
local notation "Hi" i:arg h:arg => (HomogeneousLocalization.Away (Gri i) (reesAlgebra.monomialDegreeOne h))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "std" => (originalFirstGluedStandardReesChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mark" i:arg => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i)


open BiranII.OriginalFirstPrebaseExceptionalFibre

theorem actual_original_first_prebase_exceptional_fibre_native_open
    (i : ι) {x : Polynomial (A i)} (hx : x ∈ Jb i)
    {Q : Scheme.{u}} (j : Q ⟶ Spec (CommRingCat.of (Hi i hx)))
    (κ : Q ⟶ Spec (CommRingCat.of k))
    (H : IsPullback j κ (std i hx ≫ proj) (mark i)) :
    ∃ e : Q ⟶ pullback uY (p i),
      IsPullback j e (std i hx) (pullback.fst uY (p i) ≫ m₀) ∧
      e ≫ pullback.snd uY (p i) = κ ∧ IsOpenImmersion e := by
  let E := pullback uY (p i)
  let eX : E ⟶ Zb := pullback.fst uY (p i) ≫ m₀
  let ek : E ⟶ Spec (CommRingCat.of k) := pullback.snd uY (p i)
  let β : Spec (CommRingCat.of (Hi i hx)) ⟶ Zb := std i hx
  have HE : IsPullback eX ek proj (mark i) :=
    actual_original_first_prebase_exceptional_fibre_cartesian
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i
  have hComm : (j ≫ β) ≫ proj = κ ≫ (mark i) :=
    (Category.assoc j β proj).trans H.w
  let e : Q ⟶ E := HE.lift (j ≫ β) κ hComm
  have hX : e ≫ eX = j ≫ β := HE.lift_fst _ _ _
  have hk : e ≫ ek = κ := HE.lift_snd _ _ _
  have hOuter : IsPullback j (e ≫ ek) (β ≫ proj) (mark i) := by
    rw [hk]
    exact H
  have hu : IsPullback j e β eX := IsPullback.of_bot hOuter hX.symm HE
  have hOpen : IsOpenImmersion β := actual_original_first_glued_standard_rees_open
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i hx
  exact ⟨e, hu, hk, MorphismProperty.of_isPullback (P := @IsOpenImmersion) hu hOpen⟩

end
end BiranII.OriginalFirstPrebaseExceptionalFibreNativeOpen
