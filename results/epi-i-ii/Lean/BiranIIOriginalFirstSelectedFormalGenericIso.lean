import BiranIIOriginalFirstFormalGenericFibre
import BiranIIFormalFractionSurfaceIntegral
/-! Read back the same original selected first generic object as the
genuine original Y_L, including both exact projections. Also retain
its actual map back to the original parameter, needed for the true
vertical unit and same-marked generic weighted evaluation. -/
namespace BiranII.OriginalFirstSelectedFormalGenericIso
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



open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalFirstCenterRelativeSourceDiagram




open BiranII.OriginalFirstFormalGenericFibre BiranII.OriginalFormalFractionParameter
open BiranII.FormalFractionSurfaceIntegral
local notation "L" => (FractionRing (PowerSeries k))
local notation "gk" => (Spec.map (CommRingCat.ofHom (algebraMap k L)))
local notation "gτ" => (formalFractionParameter k)
local notation "YL" => (pullback π gk)

variable {R : Type u} [CommRing R] [Algebra k R]
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
local notation "iL" => (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) L)))
local notation "q" => (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PowerSeries k) PowerSeries.X)

theorem actual_original_first_selected_formal_generic_iso
    (t : R) (E : (Spec (CommRingCat.of R)).Opens)
    (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
    (hl : (l ≫ E.ι) ≫ mu t = Spec.map (CommRingCat.ofHom q)) :
    let _X₀ := pullback Pu (mu t)
    let pX := pullback.snd Pu (mu t)
    let _X' := pullback pX E.ι
    let pE := pullback.snd pX E.ι
    let g := iL ≫ l
    let T := pullback pE g
    let pZ : T ⟶ Zb := (pullback.fst pE g ≫ pullback.fst pX E.ι) ≫ pullback.fst Pu (mu t)
    ∃ e : T ≅ YL,
      e.hom ≫ pullback.snd π gk = pullback.snd pE g ∧
      e.hom ≫ pullback.fst π gk =
        pZ ≫ proj ≫ pullback.fst π (originalParameterProjection k) ∧
      pZ ≫ Pu = pullback.snd pE g ≫ gτ := by
  intro _X₀ pX _X' pE g T pZ
  have hg : (g ≫ E.ι) ≫ mu t = gτ := by
    change ((iL ≫ l) ≫ E.ι) ≫ mu t = _
    calc
      ((iL ≫ l) ≫ E.ι) ≫ mu t = iL ≫ ((l ≫ E.ι) ≫ mu t) := by simp only [Category.assoc]
      _ = iL ≫ Spec.map (CommRingCat.ofHom q) := congrArg (iL ≫ ·) hl
      _ = gτ := actual_formal_fraction_parameter_comp k
  have H₁ : IsPullback (pullback.fst pE g) (pullback.snd pE g) pE g :=
    IsPullback.of_hasPullback pE g
  have H₂ : IsPullback (pullback.fst pX E.ι) pE pX E.ι :=
    IsPullback.of_hasPullback pX E.ι
  have H₃ : IsPullback (pullback.fst Pu (mu t)) pX Pu (mu t) :=
    IsPullback.of_hasPullback Pu (mu t)
  have H : IsPullback pZ (pullback.snd pE g) Pu ((g ≫ E.ι) ≫ mu t) :=
    (H₁.paste_horiz H₂).paste_horiz H₃
  rw [hg] at H
  obtain ⟨e,heL,heY⟩ := actual_original_first_formal_generic_fibre_iso
    (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv)
    (I := I) (hI := hI) (avoid := avoid) (owns := owns)
  let e' := H.isoPullback ≪≫ e
  refine ⟨e',?_,?_,H.w⟩
  · change (H.isoPullback.hom ≫ e.hom) ≫ pullback.snd π gk = _
    rw [Category.assoc,heL,H.isoPullback_hom_snd]
  · change (H.isoPullback.hom ≫ e.hom) ≫ pullback.fst π gk = _
    rw [Category.assoc,heY,← Category.assoc,H.isoPullback_hom_fst]
end
end BiranII.OriginalFirstSelectedFormalGenericIso
