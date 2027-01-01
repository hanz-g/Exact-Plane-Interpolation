import BiranIIOriginalFirstPrebaseStrictSurfaceOnNativeAxis
import BiranIIOriginalFirstPrebaseExceptionalFibre
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! The actual attaching locus R_i is the scheme-theoretic pullback of
the original strict subscheme and the labelled original E_i. -/
namespace BiranII.OriginalFirstPrebaseAttachingScheme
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

local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)
local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)


open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseSelectedAxisMembership BiranII.OriginalFirstPrebaseAxesExceptionalIdeal



open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian

local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))



open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalFirstStandardReesZeroFibre
open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter

open BiranII.OriginalFirstPrebaseExceptionalFibre
open BiranII.OriginalFirstPrebaseActualAxisRegularity
open BiranII.OriginalFirstPrebaseStrictSurfaceOnNativeAxis

local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)



theorem actual_original_first_prebase_attaching_scheme_cartesian (i : ι) :
    let U : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
    let J : (Zb).IdealSheafData := (U.ι ≫ m₀).ker
    let Ji := J.comap (emb i)
    ∃ r : Ji.subscheme ⟶ J.subscheme,
      IsPullback Ji.subschemeι r (emb i) J.subschemeι ∧
      IsClosedImmersion Ji.subschemeι ∧ IsClosedImmersion r := by
  intro U J Ji
  let e : pullback uY (p i) ⟶ Zb := emb i
  let cmp : Ji.subscheme ≅ pullback e J.subschemeι := J.comapIso e
  let r : Ji.subscheme ⟶ J.subscheme := cmp.hom ≫ pullback.snd e J.subschemeι
  have hf : cmp.hom ≫ pullback.fst e J.subschemeι = Ji.subschemeι := J.comapIso_hom_fst e
  have hc : Ji.subschemeι ≫ e = r ≫ J.subschemeι := by
    rw [← hf, Category.assoc, Category.assoc, pullback.condition]
  have H : IsPullback Ji.subschemeι r e J.subschemeι :=
    IsPullback.of_iso_pullback ⟨hc⟩ cmp hf rfl
  let _ : IsClosedImmersion (pullback.fst uY (p i)) :=
    actual_original_first_prebase_exceptional_fibre_closed
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i
  let _ : IsClosedImmersion m₀ := actual_original_first_prebase_absolute_cut_closed
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
  have he : IsClosedImmersion e := inferInstanceAs (IsClosedImmersion (pullback.fst uY (p i) ≫ m₀))
  exact ⟨r, H, inferInstance, MorphismProperty.of_isPullback (P := @IsClosedImmersion) H he⟩

end
end BiranII.OriginalFirstPrebaseAttachingScheme
