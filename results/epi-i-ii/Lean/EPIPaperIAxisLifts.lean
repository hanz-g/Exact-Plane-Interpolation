import EPIPaperIIndividualExceptional

/-! Determine the gluing by the uniqueness of lifts of a moving radial point. This avoids a presentation for the localization on the overlap. -/
namespace EPI.Incidence.Coble.MarkLine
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
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]

open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.RadialChart EPI.Incidence.Coble.PlaneBlowup
open MvPolynomial
attribute [local instance 2100] Field.toCommRing
variable {U : Ten → Fin 2 → K} {j : Ten}
variable (d : Separated U) (L : ProjectiveMarks.Window U j) (i : Fin 2)

variable {A : Type u} [CommRing A] [Algebra K A]

def radialMap (K : Type u) [Field K] [Algebra K A] (r s : A) : Polys K →+* A :=
  MvPolynomial.eval₂Hom (algebraMap K A) ![r,s]

theorem radialMap_C (r s : A) (t : K) : radialMap K r s (C t) = algebraMap K A t :=
  eval₂Hom_C ..

theorem radialMap_X (K : Type u) [Field K] [Algebra K A] (r s : A) (m : Fin 2) :
    radialMap K r s (X m) = ![r,s] m := eval₂Hom_X' ..

theorem radial_pair (K : Type u) [Field K] [Algebra K A] (r s t : A) (w : s * t = 1) :
    (radialMap K r s).comp (polarMap 0) = (radialMap K (r*s) t).comp (polarMap 1) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply,polarMap_C,radialMap_C]
  intro m
  fin_cases m <;> simp [polarMap_X,PlaneBlowup.ray,radialMap_X,mul_assoc,w]

theorem origin_image (K : Type u) [Field K] [Algebra K A] (r s : A) :
    (RadialChart.origin K).map ((radialMap K r s).comp (polarMap 0)) = Ideal.span {r} := by
  rw [RadialChart.origin,Set.image_univ,Ideal.map_span]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨a,⟨k,rfl⟩,rfl⟩
    rw [RingHom.comp_apply,polarMap_X,map_mul,radialMap_X]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right r _)
  apply Ideal.span_le.mpr
  rintro _ h
  obtain rfl := Set.mem_singleton_iff.mp h
  exact Ideal.subset_span ⟨X 0,Set.mem_range_self _,by
    rw [RingHom.comp_apply,polarMap_X,ray_eq,mul_one,radialMap_X];rfl⟩

theorem lifted_pair (K : Type u) [Field K] [Algebra K A] (r s t : A)
    (w : s * t = 1) (n : IsSMulRegular A r) :
    Spec.map (CommRingCat.ofHom (radialMap K r s)) ≫ RadialChart.chart K 0 =
      Spec.map (CommRingCat.ofHom (radialMap K (r*s) t)) ≫ RadialChart.chart K 1 := by
  apply (BlowCenter.sheaf (RadialChart.origin K)).blowup_hom_ext
  · change (_ ≫ _) ≫ project K = (_ ≫ _) ≫ project K
    rw [Category.assoc,Category.assoc,chart_project,chart_project,← Spec.map_comp,
      ← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp,radial_pair K r s t w]
  change ((BlowCenter.sheaf (RadialChart.origin K)).comap ((_ ≫ _) ≫ project K)).IsEffectiveCartier
  rw [Category.assoc,chart_project,← Spec.map_comp,← CommRingCat.ofHom_comp,pull_spec,origin_image,
    BlowCenter.sheaf,Ideal.map_span,Set.image_singleton]
  exact isEffectiveCartier_ofIdealTop_span_ΓSpecIso_inv n

end
end EPI.Incidence.Coble.MarkLine
