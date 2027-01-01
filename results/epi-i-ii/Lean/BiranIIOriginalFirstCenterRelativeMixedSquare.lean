import BiranIIOriginalFirstCenterOffRestrictions

namespace BiranII.OriginalFirstCenterRelativeMixedSquare
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalAbsoluteFirstCenterOffOverlap
open BiranII.OriginalFirstCenterOffRestrictions reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

private theorem pullback_over_mono_factor {T P U X : Scheme.{u}}
    (m : T ⟶ P) (r : P ⟶ U) (t : T ⟶ U) (b : U ⟶ X) [Mono b]
    (h : IsPullback m (𝟙 T) (r ≫ b) (t ≫ b)) : IsPullback m (𝟙 T) r t := by
  have hc : m ≫ r = 𝟙 T ≫ t := (cancel_mono b).mp (by
    simpa only [Category.assoc] using h.w)
  have hb : IsPullback t (𝟙 T) b (t ≫ b) :=
    IsPullback.of_vert_isIso_mono ⟨(Category.id_comp _).symm⟩
  have h' : IsPullback m (𝟙 T ≫ 𝟙 T) (r ≫ b) (t ≫ b) := by
    simpa only [Category.id_comp] using h
  exact h'.of_bot hc hb

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {Y : Scheme.{u}}
variable (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Xb" => (pullback π (originalParameterProjection k))
local notation "Ub" => (Subtype.val (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)))
local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "Jb" => (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I))
local notation "Pb" => (Proj (grade Jb))
local notation "qb" => (Proj.toSpecCoeff (R := Polynomial A) (grade Jb))
local notation "jb" => (originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv))

private theorem physical_chart_range_eq_range :
    Set.range jb = Set.range (Ub).ι := by
  let X : Scheme.{u} := Xb
  let U : X.Opens := Ub
  let j := jb
  let _ : IsOpenImmersion j :=
    actual_surface_affine_parameter_open_immersion (v := v) (π := π) (hv := hv)
  have hj : U = j.opensRange :=
    actual_first_center_affine_range_is_opensRange (v := v) (π := π) (hv := hv)
  have hr : U.ι.opensRange = U := U.opensRange_ι
  exact (congrArg (fun T : X.Opens => (T : Set ↥X)) hj.symm).trans
    (congrArg (fun T : X.Opens => (T : Set ↥X)) hr.symm)

def originalFirstChartBaseFactor : Spec (CommRingCat.of (Polynomial A)) ⟶ (Ub).toScheme :=
  IsOpenImmersion.lift (Ub).ι jb (le_of_eq (physical_chart_range_eq_range (v := v) (π := π) (hv := hv)))

theorem actual_original_first_chart_base_factor_fac :
    originalFirstChartBaseFactor (v := v) (π := π) (hv := hv) ≫ (Ub).ι = jb :=
  IsOpenImmersion.lift_fac _ _ _

variable {ι : Type w} [Finite ι] (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (i : ι)
variable (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
variable (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
variable (hp : Set.range (p i) ⊆ Set.range v)

theorem actual_first_rees_off_open_cartesian_over_range {T : (Xb).Opens}
    (hU : T ≤ Ub) (hW : T ≤ Wb) :
    IsPullback
      (originalFirstOffRestriction (v := v) (π := π) (hv := hv) (I := I)
        (p := p) (hbase := hbase) (i := i) (avoid := avoid) (hI := hI) (hp := hp) (le_inf hU hW))
      (𝟙 T.toScheme) (qb ≫ originalFirstChartBaseFactor (v := v) (π := π) (hv := hv))
      ((Xb).homOfLE hU) := by
  let X : Scheme.{u} := Xb
  let U : X.Opens := Ub
  let S : Scheme.{u} := Spec (CommRingCat.of (Polynomial A))
  let P : Scheme.{u} := Pb
  let q : P ⟶ S := qb
  let b : S ⟶ U.toScheme := originalFirstChartBaseFactor (v := v) (π := π) (hv := hv)
  let t : T.toScheme ⟶ U.toScheme := X.homOfLE hU
  let j : S ⟶ X := jb
  let m : T.toScheme ⟶ P := originalFirstOffRestriction (v := v) (π := π) (hv := hv) (I := I)
    (p := p) (hbase := hbase) (i := i) (avoid := avoid) (hI := hI) (hp := hp) (le_inf hU hW)
  have hj : b ≫ U.ι = j :=
    actual_original_first_chart_base_factor_fac (v := v) (π := π) (hv := hv)
  have hq : (q ≫ b) ≫ U.ι = q ≫ j :=
    (Category.assoc q b U.ι).trans (congrArg (fun r : S ⟶ X => q ≫ r) hj)
  have ht : t ≫ U.ι = T.ι := X.homOfLE_ι hU
  have hD : IsPullback m (𝟙 T.toScheme) (q ≫ j) T.ι :=
    actual_first_off_restriction_cartesian (v := v) (π := π) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (i := i) (avoid := avoid) (hI := hI) (hp := hp) (le_inf hU hW)
  have h : IsPullback m (𝟙 T.toScheme) ((q ≫ b) ≫ U.ι) (t ≫ U.ι) := by
    rw [hq, ht]
    exact hD
  exact pullback_over_mono_factor m (q ≫ b) t U.ι h

end
end BiranII.OriginalFirstCenterRelativeMixedSquare
