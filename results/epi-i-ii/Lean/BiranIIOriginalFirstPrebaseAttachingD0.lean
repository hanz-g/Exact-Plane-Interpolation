import BiranIIOriginalFirstPrebaseAttachingScheme
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! The unweighted original D₀ factor on the true attaching scheme. This does not compare the
exceptional invertible twists. -/
namespace BiranII.OriginalFirstPrebaseAttachingD0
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
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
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



open BiranII.OriginalFirstPrebaseAttachingScheme
open Scheme.Modules

theorem actual_original_first_prebase_attaching_D0_fibre
    (i : ι) (D₀ : Y.Modules) :
    let U : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
    let J : (Zb).IdealSheafData := (U.ι ≫ m₀).ker
    let Ji := J.comap (emb i)
    let toY : Zb ⟶ Y := proj ≫ pullback.fst π (originalParameterProjection k)
    let base : Ji.subscheme ⟶ Spec (CommRingCat.of k) :=
      Ji.subschemeι ≫ pullback.snd uY (p i)
    ∃ r : Ji.subscheme ⟶ J.subscheme,
      IsPullback Ji.subschemeι r (emb i) J.subschemeι ∧
      r ≫ (J.subschemeι ≫ toY) = base ≫ p i ∧
      Nonempty (((Scheme.Modules.pullback r).obj
          ((Scheme.Modules.pullback (J.subschemeι ≫ toY)).obj D₀)) ≅
        ((Scheme.Modules.pullback base).obj ((Scheme.Modules.pullback (p i)).obj D₀))) := by
  intro U J Ji toY base
  obtain ⟨r, Hr, _, _⟩ := actual_original_first_prebase_attaching_scheme_cartesian
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i
  let y := pullback.fst π (originalParameterProjection k)
  have hu : m₀ ≫ toY = uY := (Category.assoc m₀ proj y).symm.trans
    (actual_original_first_prebase_absolute_zero_to_surface_readback
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)).symm
  let f := pullback.fst uY (p i)
  let ek := pullback.snd uY (p i)
  have hE : (emb i) ≫ toY = ek ≫ p i :=
    (Category.assoc f m₀ toY).trans
      ((congrArg (f ≫ ·) hu).trans (pullback.condition (f := uY) (g := p i)))
  let outer : J.subscheme ⟶ Y := J.subschemeι ≫ toY
  have h : r ≫ outer = base ≫ p i := by
    calc
      r ≫ outer = (r ≫ J.subschemeι) ≫ toY := (Category.assoc r J.subschemeι toY).symm
      _ = (Ji.subschemeι ≫ emb i) ≫ toY := congrArg (· ≫ toY) Hr.w.symm
      _ = Ji.subschemeι ≫ (emb i ≫ toY) := Category.assoc Ji.subschemeι (emb i) toY
      _ = Ji.subschemeι ≫ (ek ≫ p i) := congrArg (Ji.subschemeι ≫ ·) hE
      _ = base ≫ p i := (Category.assoc Ji.subschemeι ek (p i)).symm
  exact ⟨r, Hr, h, ⟨(Scheme.Modules.pullbackComp r outer).app D₀ ≪≫
    (Scheme.Modules.pullbackCongr h).app D₀ ≪≫
      ((Scheme.Modules.pullbackComp base (p i)).app D₀).symm⟩⟩

end
end BiranII.OriginalFirstPrebaseAttachingD0
