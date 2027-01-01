import BiranIIOriginalFirstPrebaseExceptionalProjectiveMap
import BiranIINativeReesProjectiveScalarStructure

/-! The literal original E_i projective map is over the original Spec k,
not over a chosen abstract isomorphic residue ring. -/
namespace BiranII.OriginalFirstPrebaseExceptionalProjectiveOverGround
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
local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))
local notation "tag" i:arg => (FirstCenterTag.marked (U := Ub) (W := Wb) i)
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))
local notation "jb" i:arg => (originalSurfaceAffineParameterMap (v := v i) (π := π) (hv := hv i))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "leg" i:arg => (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i))
local notation "Gri" i:arg => (grade (Jb i))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)


open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian

local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))



open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter

open BiranII.OriginalFirstPrebaseExceptionalFibre

local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)
local notation "mark" i:arg => (originalSurfaceZeroRosterMark
  (π := π) (p := p) (hbase := hbase) i)

open BiranII.OriginalFirstPrebaseExceptionalOwnMarkedRees
open BiranII.NativeReesHomogeneousCoordinates
attribute [local instance] MvPolynomial.gradedAlgebra



open BiranII.NativeReesProjectiveScalarStructure

theorem actual_original_first_prebase_exceptional_projective_over_ground
    (i : ι) (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (b : pullback uY (p i) ⟶ Proj (Gri i)) (hb : b ≫ leg i = emb i) :
    let P := MvPolynomial (Option (Fin 2)) k
    let S := Polynomial (A i)
    let F : P →+* S := originalFirstPrebaseCoordinateCoeff coord
    let x : Option (Fin 2) → S := fun a => F (MvPolynomial.X a)
    let hJ : Ideal.span (Set.range x) = Jb i :=
      BiranII.OriginalFirstPrebaseThreeChartCover.actual_original_first_prebase_three_generators (π := π) (p := p) (hbase := hbase)
        (i := i) (v := v i) (hv := hv i) (I := I)
        (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer
    let hx : ∀ a, x a ∈ Jb i := fun a => hJ ▸ Ideal.subset_span ⟨a, rfl⟩
    let GP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
    let g : Proj (Gri i) ⟶ Proj GP :=
      nativeReesProjectiveCoordinates (algebraMap k S) (Jb i) x hx hJ
    (b ≫ g) ≫ Proj.toSpecCoeff (R := k) GP = pullback.snd uY (p i) := by
  intro P S F x hJ hx GP g
  let l : Proj (Gri i) ⟶ Zb := leg i
  have hbl : b ≫ l = emb i := hb
  let U : (Xb).Opens := Ub i
  let aff : Spec (CommRingCat.of S) ⟶ U.toScheme :=
    originalFirstChartBaseFactor (v := v i) (π := π) (hv := hv i)
  let coeff : Proj (Gri i) ⟶ Spec (CommRingCat.of S) :=
    Proj.toSpecCoeff (R := S) (Gri i)
  let ek := pullback.snd uY (p i)
  let f : S →+* k := Polynomial.eval₂RingHom (AlgHom.toRingHom (ρi i)) (0 : k)
  let u₀ := Spec.map (CommRingCat.ofHom f)
  let c : k →+* S := algebraMap k S
  let scalar := Spec.map (CommRingCat.ofHom c)
  have Hl : IsPullback (coeff ≫ aff) l U.ι proj :=
    actual_original_first_glued_chart_cartesian
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) (tag i)
  have ha : aff ≫ U.ι = jb i :=
    actual_original_first_chart_base_factor_fac (v := v i) (π := π) (hv := hv i)
  have hLeg : l ≫ proj = coeff ≫ jb i := Hl.w.symm.trans
    ((Category.assoc coeff aff U.ι).trans (congrArg (coeff ≫ ·) ha))
  have hmark : u₀ ≫ jb i = mark i :=
    actual_affine_zero_mark_is_original_product_mark (v := v i) (p := p i)
      (π := π) (hv := hv i) (hp := owns i) (hpk := hbase i)
  have hE : emb i ≫ proj = ek ≫ mark i :=
    (actual_original_first_prebase_exceptional_fibre_cartesian
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i).w
  let _ : IsOpenImmersion (jb i) :=
    actual_surface_affine_parameter_open_immersion (v := v i) (π := π) (hv := hv i)
  have hCoeff : b ≫ coeff = ek ≫ u₀ := by
    apply (cancel_mono (jb i)).mp
    calc
      (b ≫ coeff) ≫ jb i = b ≫ (coeff ≫ jb i) := Category.assoc b coeff (jb i)
      _ = b ≫ (l ≫ proj) := congrArg (fun (a : Proj (Gri i) ⟶ Xb) => b ≫ a) hLeg.symm
      _ = (b ≫ l) ≫ proj := (Category.assoc b l proj).symm
      _ = (emb i) ≫ proj := congrArg (· ≫ proj) hbl
      _ = ek ≫ mark i := hE
      _ = ek ≫ (u₀ ≫ jb i) := congrArg (ek ≫ ·) hmark.symm
      _ = (ek ≫ u₀) ≫ jb i := (Category.assoc ek u₀ (jb i)).symm
  have hc : f.comp c = RingHom.id k := by
    apply RingHom.ext
    intro r
    change Polynomial.eval₂ (AlgHom.toRingHom (ρi i)) (0 : k)
      (Polynomial.C (algebraMap k (A i) r)) = r
    rw [Polynomial.eval₂_C]
    exact AlgHom.commutes (ρi i) r
  have hu : u₀ ≫ scalar = 𝟙 (Spec (CommRingCat.of k)) := by
    change Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom c) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hc, CommRingCat.ofHom_id, Spec.map_id]
  have hg : g ≫ Proj.toSpecCoeff (R := k) GP = coeff ≫ scalar :=
    native_rees_projective_preserves_original_scalar c (Jb i) x hx hJ
  rw [Category.assoc, hg, ← Category.assoc, hCoeff, Category.assoc, hu, Category.comp_id]

end
end BiranII.OriginalFirstPrebaseExceptionalProjectiveOverGround
