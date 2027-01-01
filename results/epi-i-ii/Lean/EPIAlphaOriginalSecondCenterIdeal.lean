import EPIAlphaOriginalCenterEffectiveCartier

/-! The actual prospective second centre is the old sextic embedded in
the one first marked DVR surface of the simultaneous curve family.
No new sextic, field, roster or arc is chosen. -/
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

def alphaActualSecondCenter (V : Cover Y s) (t : central e ⟶ Surface W) :
    (Surface W).IdealSheafData :=
  ((FiberEquation.center V).subschemeι ≫ t).ker

theorem alpha_actual_old_fibre_closed
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    IsClosedImmersion t := by
  have h₀ : IsClosedImmersion
      (PlaneBase.ofRing (PowerSeries.constantCoeff : PowerSeries K →+* K)) := by
    change IsClosedImmersion (Spec.map
      (CommRingCat.ofHom (PowerSeries.constantCoeff : PowerSeries K →+* K)))
    exact IsClosedImmersion.spec_of_surjective _ PowerSeries.constantCoeff_surj
  exact MorphismProperty.of_isPullback h.square.flip h₀

theorem alpha_actual_second_center_closed
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    IsClosedImmersion ((FiberEquation.center V).subschemeι ≫ t) := by
  let _ : IsClosedImmersion t := alpha_actual_old_fibre_closed h
  infer_instance

theorem alpha_actual_second_center_comap_old
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    (alphaActualSecondCenter V t).comap t = FiberEquation.center V := by
  let _ : IsClosedImmersion t := alpha_actual_old_fibre_closed h
  let i := (FiberEquation.center V).subschemeι
  let _ : IsClosedImmersion (i ≫ t) := alpha_actual_second_center_closed (V := V) h
  have H₀ : IsPullback (𝟙 (FiberEquation.center V).subscheme) i (i ≫ t) t :=
    IsPullback.of_horiz_isIso_mono ⟨Category.id_comp (i ≫ t)⟩
  have H : IsPullback i (𝟙 (FiberEquation.center V).subscheme) t (i ≫ t) := H₀.flip
  have h₁ : (H.isoPullback.hom ≫ pullback.fst t (i ≫ t)).ker = i.ker :=
    congrArg (fun f => f.ker) H.isoPullback_hom_fst
  have h₂ : (H.isoPullback.hom ≫ pullback.fst t (i ≫ t)).ker = (i ≫ t).ker.comap t := by
    rw [Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  exact (h₂.symm.trans h₁).trans (Scheme.IdealSheafData.ker_subschemeι _)

variable [CharZero K] [IsAlgClosed K]

theorem alpha_actual_second_center_comap_cartier
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    ((alphaActualSecondCenter V t).comap t).IsEffectiveCartier := by
  rw [alpha_actual_second_center_comap_old h]
  exact alpha_actual_center_effectiveCartier a h

end
end EPI.Incidence.Coble.ActualSecondGeometry
