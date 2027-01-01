import BiranIIOriginalFirstGluedStandardReesChart
import BiranIIOriginalFirstPrebaseAxesExceptionalIdeal
import TauCeti.RingTheory.ReesAlgebra.AffineBlowup
import BiranIISurjectiveKernelSquare

/-! The quotient of each actual original native Rees chart by the
extension of the whole original centre is the actual labelled exceptional fibre. The
residue point is the original evaluate-at-(p_i,0) point, not a model. -/
namespace BiranII.OriginalFirstPrebaseNativeExceptionalFullIdeal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstGluedStandardReesChart
open reesAlgebra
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
local notation "jb" i:arg => (originalSurfaceAffineParameterMap (v := v i) (π := π) (hv := hv i))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "Gri" i:arg => (grade (Jb i))
local notation "Hi" i:arg h:arg => (HomogeneousLocalization.Away (Gri i) (reesAlgebra.monomialDegreeOne h))

local notation "std" => (originalFirstGluedStandardReesChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstPrebaseSelectedAxisMembership BiranII.OriginalFirstPrebaseAxesExceptionalIdeal
open BiranII.SurjectiveKernelSquare BiranII.OriginalAbsoluteAffineTauCenter

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))
local notation "mi" i:arg => (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i)


theorem actual_original_first_prebase_native_exceptional_full_ideal
    (i : ι) {x : Polynomial (A i)} (hx : x ∈ Jb i) :
    let H := Hi i hx
    let c : Polynomial (A i) →+* H := algebraMap (Polynomial (A i)) H
    let B : Ideal H := Ideal.map c (Jb i)
    let q : H →+* H ⧸ B := Ideal.Quotient.mk B
    ∃ κ : k →+* H ⧸ B,
      IsPullback (Spec.map (CommRingCat.ofHom q)) (Spec.map (CommRingCat.ofHom κ))
        (std i hx ≫ proj) (mi i) := by
  intro H c B q
  let f : Polynomial (A i) →+* k := Polynomial.eval₂RingHom (AlgHom.toRingHom (ρi i)) (0 : k)
  let u : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (Polynomial (A i))) :=
    Spec.map (CommRingCat.ofHom f)
  have hf : Function.Surjective f := by
    intro b
    use Polynomial.C (algebraMap k (A i) b)
    change Polynomial.eval₂ (AlgHom.toRingHom (ρi i)) (0 : k)
      (Polynomial.C (algebraMap k (A i) b)) = b
    rw [Polynomial.eval₂_C]
    exact AlgHom.commutes (ρi i) b
  have hJ : Jb i = RingHom.ker f :=
    (actual_first_center_chart_ideal_readback (v := v i) (π := π) (hv := hv i)
      (p := p) (hbase := hbase) (i := i) (I := I) (avoid := avoid i)
      (hI := hI) (hp := owns i)).trans
      (actual_absolute_affine_tau_center (AlgHom.toRingHom (ρi i))).symm
  have hk : (RingHom.ker f).map c = RingHom.ker q :=
    (congrArg (Ideal.map c) hJ).symm.trans (Ideal.mk_ker (I := B)).symm
  have hKer : RingHom.ker f ≤ RingHom.ker (q.comp c) :=
    (RingHom.comap_ker q c) ▸ (Ideal.map_le_iff_le_comap).mp hk.le
  let κ : k →+* H ⧸ B := f.liftOfSurjective hf ⟨q.comp c, hKer⟩
  have hC : q.comp c = κ.comp f := (f.liftOfSurjective_comp hf ⟨q.comp c, hKer⟩).symm
  have hRing : IsPushout (CommRingCat.ofHom c) (CommRingCat.ofHom f)
      (CommRingCat.ofHom q) (CommRingCat.ofHom κ) :=
    isPushout_of_surjective_ker_map c f q κ hf Ideal.Quotient.mk_surjective hC hk
  have Hloc := isPullback_SpecMap_of_isPushout _ _ _ _ hRing
  have hu : u ≫ jb i = mi i :=
    actual_affine_zero_mark_is_original_product_mark
      (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i)
  let _ : IsOpenImmersion (jb i) :=
    actual_surface_affine_parameter_open_immersion (v := v i) (π := π) (hv := hv i)
  have Hmark : IsPullback u (𝟙 (Spec (CommRingCat.of k))) (jb i) (mi i) :=
    IsPullback.of_vert_isIso_mono ⟨hu.trans (Category.id_comp _).symm⟩
  have hNative : std i hx ≫ proj = Spec.map (CommRingCat.ofHom c) ≫ jb i :=
    actual_original_first_glued_standard_rees_over_product
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) i hx
  refine ⟨κ, ?_⟩
  rw [hNative]
  simpa only [Category.comp_id] using Hloc.paste_vert Hmark

end
end BiranII.OriginalFirstPrebaseNativeExceptionalFullIdeal
