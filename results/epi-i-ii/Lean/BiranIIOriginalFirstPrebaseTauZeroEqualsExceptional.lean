import BiranIIOriginalFirstPrebaseNativeTauExceptionalChart
import BiranIIOriginalFirstStandardReesZeroFibre
import BiranIIOriginalFirstPrebaseExceptionalFibreNativeOpen
import BiranIIOriginalFirstPrebaseStrictSurfaceImage

/-! The two actual original global ideal restrictions to the τ-arm
are identical because their closed-pullback quotient arrows coincide. -/
namespace BiranII.OriginalFirstPrebaseTauZeroEqualsExceptional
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
local notation "Gri" i:arg => (grade (Jb i))
local notation "Hi" i:arg h:arg => (HomogeneousLocalization.Away (Gri i) (reesAlgebra.monomialDegreeOne h))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "std" => (originalFirstGluedStandardReesChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)


open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseSelectedAxisMembership BiranII.OriginalFirstPrebaseAxesExceptionalIdeal



open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian

local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))



open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalFirstStandardReesZeroFibre

open BiranII.OriginalFirstPrebaseExceptionalFibre
open BiranII.OriginalFirstPrebaseExceptionalFibreNativeOpen

local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)
local notation "imm" K:arg => (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)))

open BiranII.OriginalFirstPrebaseNativeTauExceptionalChart

private theorem closed_kernel_comap_of_actual_square
    {A B X Y : Scheme.{u}} (j : A ⟶ X) (ℓ : A ⟶ B) (β : X ⟶ Y) (f : B ⟶ Y)
    [IsClosedImmersion f] (H : IsPullback j ℓ β f) :
    f.ker.comap β = j.ker := by
  have he : H.isoPullback.hom ≫ pullback.fst β f = j := H.isoPullback_hom_fst
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion f β, ← he,
    Scheme.Hom.ker_comp_of_isIso]


theorem actual_original_first_prebase_tau_zero_equals_exceptional_ideal
    (i : ι) :
    let hx := actual_first_center_chart_tau_mem (π := π) (p := p) (hbase := hbase)
      (i := i) (v := v i) (hv := hv i) (I := I) (hI := hI) (avoid := avoid i) (hp := owns i)
    (m₀).ker.comap (std i hx) = ((emb i).ker).comap (std i hx) := by
  intro hx
  let H := Hi i hx
  let c : Polynomial (A i) →+* H := algebraMap (Polynomial (A i)) H
  let D : Ideal H := Ideal.span ({c Polynomial.X} : Set H)
  let β : Spec (CommRingCat.of H) ⟶ Zb := std i hx
  let eX : pullback uY (p i) ⟶ Zb := emb i
  obtain ⟨ℓ, Hl, _, _⟩ := actual_original_first_standard_rees_zero_chart_open (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i hx
  have Hl' : IsPullback (imm D) ℓ β m₀ := Hl
  obtain ⟨κ, Hκ⟩ := actual_original_first_prebase_native_tau_exceptional_chart (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i
  obtain ⟨e, He, _, _⟩ := actual_original_first_prebase_exceptional_fibre_native_open (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
    i hx (imm D) (Spec.map (CommRingCat.ofHom κ)) Hκ
  let _ : IsClosedImmersion m₀ := actual_original_first_prebase_absolute_cut_closed (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  let _ : IsClosedImmersion (pullback.fst uY (p i)) :=
    actual_original_first_prebase_exceptional_fibre_closed (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i
  let _ : IsClosedImmersion eX := by
    change IsClosedImmersion (pullback.fst uY (p i) ≫ m₀)
    infer_instance
  have h₁ : (m₀).ker.comap β = (imm D).ker := closed_kernel_comap_of_actual_square _ _ _ _ Hl'
  have h₂ : eX.ker.comap β = (imm D).ker := closed_kernel_comap_of_actual_square _ _ _ _ He
  exact h₁.trans h₂.symm

end
end BiranII.OriginalFirstPrebaseTauZeroEqualsExceptional
