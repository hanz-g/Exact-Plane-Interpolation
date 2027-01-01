import EPIAlphaOriginalSecondCenterIdeal
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! Real affine reduction of the first Alpha marked DVR surface. These
equations are obtained from the same old Cartesian square, not by
introducing an abstract local model. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.RadialChart
universe u
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K}
variable {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q}
variable {V : Cover Y s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

abbrev alphaActualCoeff (W : Ten → Fin 2 → PowerSeries K) (U : (Surface W).affineOpens) :
    PowerSeries K →+* Γ(Surface W,U.val) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (PowerSeries K))).inv ≫
    (family W).appLE ⊤ U.val le_top).hom

abbrev alphaActualTau (W : Ten → Fin 2 → PowerSeries K) (U : (Surface W).affineOpens) :
    Γ(Surface W,U.val) := alphaActualCoeff W U (PowerSeries.X : PowerSeries K)

def alphaActualOldOpen
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (U : (Surface W).affineOpens) : (central e).affineOpens := by
  let _ : IsClosedImmersion t := alpha_actual_old_fibre_closed h
  exact ⟨t ⁻¹ᵁ U.val, U.property.preimage t⟩

abbrev alphaActualReduction
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (U : (Surface W).affineOpens) :
    Γ(Surface W,U.val) →+* Γ(central e,(alphaActualOldOpen h U).val) :=
  (t.app U.val).hom

theorem alpha_actual_affine_reduction_surjective
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (U : (Surface W).affineOpens) :
    Function.Surjective (alphaActualReduction h U) := by
  let _ : IsClosedImmersion t := alpha_actual_old_fibre_closed h
  exact t.app_surjective U.val U.property

private theorem alpha_base_coefficient_kernel : RingHom.ker
    (PowerSeries.constantCoeff : PowerSeries K →+* K) =
      Ideal.span (Set.singleton (PowerSeries.X : PowerSeries K)) := by
  apply Ideal.ext
  intro x
  exact RingHom.mem_ker.trans (PowerSeries.X_dvd_iff.symm.trans Ideal.mem_span_singleton.symm)

theorem alpha_actual_affine_reduction_kernel
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (U : (Surface W).affineOpens) :
    RingHom.ker (alphaActualReduction h U) = Ideal.span (Set.singleton (alphaActualTau W U)) := by
  let R := PowerSeries K
  let p := family W
  let c := CommRingCat.ofHom (PowerSeries.constantCoeff : R →+* K)
  let _ : IsClosedImmersion t := alpha_actual_old_fibre_closed h
  let _ : IsClosedImmersion (Spec.map c) :=
    IsClosedImmersion.spec_of_surjective c PowerSeries.constantCoeff_surj
  have H : IsPullback t (family (specialList e)) p (Spec.map c) := h.square
  have hκ : t.ker = (Spec.map c).ker.comap p :=
    (congrArg (fun f => f.ker) H.isoPullback_hom_fst.symm).trans
      ((Scheme.Hom.ker_comp_of_isIso H.isoPullback.hom _).trans
        (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion _ _))
  let J : Ideal R := Ideal.span (Set.singleton (PowerSeries.X : R))
  let ρ := alphaActualCoeff W U
  have hc : (Spec.map c).ker =
      Scheme.IdealSheafData.ofIdealTop (J.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom) :=
    (Scheme.Hom.ker_Spec_map c).trans
      (congrArg (fun I : Ideal R =>
        Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom))
        alpha_base_coefficient_kernel)
  calc
    _ = t.ker.ideal U := (Scheme.Hom.ker_apply t U).symm
    _ = ((Spec.map c).ker.comap p).ideal U := congrArg
      (fun I : (Surface W).IdealSheafData => I.ideal U) hκ
    _ = ((Scheme.IdealSheafData.ofIdealTop
      (J.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).comap p).ideal U :=
      congrArg (fun I => (I.comap p).ideal U) hc
    _ = J.map ρ := by
      simp only [Scheme.IdealSheafData.comap_ofIdealTop,Scheme.IdealSheafData.ofIdealTop_ideal,
        Ideal.map_map, ρ,alphaActualCoeff,Scheme.Hom.appLE]
      rfl
    _ = _ := (Ideal.map_span ρ (Set.singleton (PowerSeries.X : R))).trans
      (congrArg Ideal.span (Set.image_singleton (f := ⇑ρ) (a := (PowerSeries.X : R))))

theorem alpha_actual_affine_center_comap
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (U : (Surface W).affineOpens) :
    (alphaActualSecondCenter V t).ideal U =
      ((FiberEquation.center V).ideal (alphaActualOldOpen h U)).comap (alphaActualReduction h U) := by
  let i := (FiberEquation.center V).subschemeι
  let _ : IsClosedImmersion t := alpha_actual_old_fibre_closed h
  let _ : IsClosedImmersion (i ≫ t) := alpha_actual_second_center_closed (V := V) h
  let V₀ := alphaActualOldOpen h U
  let f := (t.app U.val).hom
  let g := (i.app (t ⁻¹ᵁ U.val)).hom
  have hD : (FiberEquation.center V).ideal V₀ = RingHom.ker g :=
    (congrArg (fun I : (central e).IdealSheafData => I.ideal V₀)
      (Scheme.IdealSheafData.ker_subschemeι (FiberEquation.center V))).symm.trans
      (Scheme.Hom.ker_apply i V₀)
  change (i ≫ t).ker.ideal U = ((FiberEquation.center V).ideal V₀).comap f
  exact (Scheme.Hom.ker_apply (i ≫ t) U).trans
    ((show RingHom.ker ((i ≫ t).app U.val).hom = RingHom.ker (g.comp f) from rfl).trans
      ((RingHom.comap_ker g f).symm.trans (congrArg (Ideal.comap f) hD.symm)))

theorem alpha_actual_flat_parameter_regular
    [Flat (family W)] (U : (Surface W).affineOpens) :
    IsRegular (alphaActualTau W U) := by
  let R := PowerSeries K
  let B := Γ(Surface W,U.val)
  let p := family W
  let ρ := alphaActualCoeff W U
  have hp : (p.appLE ⊤ U.val le_top).hom.Flat :=
    p.flat_appLE (isAffineOpen_top _) U.property le_top
  have hIso : (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom.Flat :=
    RingHom.Flat.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv)
  have hρ : ρ.Flat := hIso.comp hp
  let _ : Algebra R B := ρ.toAlgebra
  let _ : Module.Flat R B := hρ
  have hX : (PowerSeries.X : R) ∈ nonZeroDivisors R :=
    mem_nonZeroDivisors_iff_ne_zero.mpr PowerSeries.X_ne_zero
  have hR : IsSMulRegular B (PowerSeries.X : R) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors hX
  apply (Commute.isRegular_iff (fun x : B => mul_comm (ρ PowerSeries.X) x)).mpr
  intro a b hab
  apply hR
  change ρ PowerSeries.X * a = ρ PowerSeries.X * b
  exact hab

end
end EPI.Incidence.Coble.ActualSecondGeometry
