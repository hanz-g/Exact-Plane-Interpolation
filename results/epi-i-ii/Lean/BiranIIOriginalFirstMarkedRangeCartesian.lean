import BiranIIOriginalFirstCenterRelativeGlued
import BiranIIOriginalFirstCenterRangeReesProj

/-! The actual first marked glued chart in the canonical affine
range coefficient ring. This is just the checked original polynomial
chart and checked range Rees isomorphism, retaining all arrows into
the real global first scheme. Used in the actual formal pulled atlas. -/
namespace BiranII.OriginalFirstMarkedRangeCartesian
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstCenterRangeReesProj reesAlgebra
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

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "leg" i:arg => (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i))


theorem actual_original_first_marked_range_cartesian (i : ι) :
    let U := originalFirstCenterAffineRange (v := v i) (π := π) (hv := hv i)
    let e := originalFirstRangeReesProjIso (v := v i) (π := π) (hv := hv i) (I := I)
    IsPullback (Proj.toSpecCoeff (reesAlgebra.grade (I.ideal U)))
      (e.inv ≫ leg i) U.property.fromSpec proj := by
  intro U e
  let P₀ := Proj (grade (Jb i))
  let P := Proj (grade (I.ideal U))
  let l₀ : P₀ ⟶ Zb := leg i
  let e₀ : P₀ ≅ P := e
  let q₀ : P₀ ⟶ Spec (CommRingCat.of (Polynomial (A i))) := Proj.toSpecCoeff (grade (Jb i))
  let q : P ⟶ Spec Γ(Xb,U.val) := Proj.toSpecCoeff (grade (I.ideal U))
  let c : Spec (CommRingCat.of (Polynomial (A i))) ⟶ U.val.toScheme :=
    originalFirstChartBaseFactor (v := v i) (π := π) (hv := hv i)
  let g : Spec (CommRingCat.of (Polynomial (A i))) ⟶ Spec Γ(Xb,U.val) :=
    Spec.map (CommRingCat.ofHom
      (originalFirstCenterRangeCoefficients (v := v i) (π := π) (hv := hv i)).toRingHom)
  have H : IsPullback (q₀ ≫ c) l₀ U.val.ι proj :=
    actual_original_first_glued_chart_cartesian (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i)
  have hC : g ≫ U.property.isoSpec.inv = c := by
    apply (cancel_mono U.val.ι).mp
    rw [Category.assoc,U.property.isoSpec_inv_ι]
    exact (actual_first_center_range_fromSpec (v := v i) (π := π) (hv := hv i)).trans
      (actual_original_first_chart_base_factor_fac (v := v i) (π := π) (hv := hv i)).symm
  have hE : e₀.hom ≫ q = q₀ ≫ g :=
    actual_first_range_proj_over_spec (v := v i) (π := π) (hv := hv i) (I := I)
  refine H.of_iso e₀ U.property.isoSpec (.refl _) (.refl _) ?_ ?_ ?_ ?_
  · calc
      (q₀ ≫ c) ≫ U.property.isoSpec.hom = q₀ ≫ g := by
        simp only [← hC,Category.assoc,Iso.inv_hom_id,Category.comp_id]
      _ = e₀.hom ≫ q := hE.symm
  · change l₀ ≫ 𝟙 Zb = e₀.hom ≫ (e₀.inv ≫ l₀)
    have hCancel : e₀.hom ≫ (e₀.inv ≫ l₀) = l₀ :=
      (Category.assoc e₀.hom e₀.inv l₀).symm.trans
        ((congrArg (fun f : P₀ ⟶ P₀ => f ≫ l₀) e₀.hom_inv_id).trans
          (Category.id_comp l₀))
    exact (Category.comp_id l₀).trans hCancel.symm
  · change U.val.ι ≫ 𝟙 _ = U.property.isoSpec.hom ≫ U.property.fromSpec
    rw [Category.comp_id,← U.property.isoSpec_inv_ι,← Category.assoc,Iso.hom_inv_id,Category.id_comp]
  · simp

end
end BiranII.OriginalFirstMarkedRangeCartesian
