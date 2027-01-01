import EPIPaperIActualOriginalGentleConormalGlobalSection
import BiranIINativeFormalClosedFibreAffine
import BiranIINativePrincipalClosedSectionsResidue
import EPIThickeningCentralDivisor
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.PowerSeries.Inverse

/-! A primitive section of the literal original slow total conormal: its restriction to the actual parameter-zero ideal is nonzero. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open EPI.Incidence.Coble.ModifiedCentre (gentleStrict)
open EPI.Incidence.Coble.CurveEuler (curveMap)
open EPI.Incidence.Coble.Thickness (diskMap baseMap)
open EPI.ActualNormalConnecting (conormalBundle overClosed)
open EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry.Scheme.Modules
attribute [local instance] Hartogs.over overClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeFormalClosedFibreAffine BiranII.NativePrincipalClosedSectionsResidue
open BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
open IsLocalRing
universe u
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {μ : Geometric K} {V : Cover T (μ • s)}
variable {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

theorem actual_original_gentle_conormal_primitive_section
    (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (hμ : μ ≠ 0) (d : ModifiedFamily.Simultaneous a h)
    (N : SectionCurve.SamePair v f s)
    (hi : IntegralFiber.IntegralPair v f s)
    (hs : SmoothFiber.SmoothProper v 6 s)
    (he : CurveEuler.On (curveMap v 6 s) 0) :
    let D := gentleStrict V t
    let p := baseMap D (diskMap V t)
    let I := (pullback.fst p (Spec.map (CommRingCat.ofHom
      (PowerSeries.constantCoeff (R:=K))))).ker
    let M := conormalBundle (actual_gentle_strict_cartier a h)
    ∃ u : Γ(M.obj,⊤), I.subschemeι.pullbackSections M.obj ⊤ u ≠ 0 := by
  intro D p I M
  let _ : D.subscheme.Over (Spec (.of (PowerSeries K))) := ⟨p⟩
  let _ : D.subscheme.Over (Spec (.of K)) := ⟨p ≫ CurveEuler.fieldMap K⟩
  let _ : I.subscheme.Over (Spec (.of K)) := ⟨I.subschemeι ≫ p ≫ CurveEuler.fieldMap K⟩
  let _ : I.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : IsProper (D.subscheme ↘ Spec (.of (PowerSeries K))) := (Thickness.subscheme_map d.slow).1
  have : Flat (D.subscheme ↘ Spec (.of (PowerSeries K))) := (Thickness.subscheme_map d.slow).2
  have := LocallyOfFiniteType.isLocallyNoetherian (D.subscheme ↘ Spec (.of (PowerSeries K)))
  have := finite_cohomology_of_isProper (PowerSeries K) M.obj 0
  have : Module.Finite (PowerSeries K) Γ(M.obj,⊤) :=
    Module.Finite.equiv (cohomologyZeroBaseLinearEquiv (PowerSeries K) D.subscheme M.obj)
  let τ := baseRingToGlobalSections (PowerSeries K) D.subscheme (PowerSeries.X : PowerSeries K)
  let T₀ := nativeActualGroundSectionsMap K (M.obj.globalSectionsSmul τ)
  obtain ⟨q,hq,hread⟩ := actual_native_principal_closed_sections_residue_injection K I M.obj
      (EPI.ExtRow.Thickening.frames_line M) τ
      (actual_native_DVR_closed_fibre_ideal K)
      (actual_native_DVR_flat_parameter_regular K)
  obtain ⟨w,hw⟩ := actual_original_gentle_conormal_global_section_nonzero a h hμ d N hi hs he
  have hX (u : Γ(M.obj,⊤)) : (PowerSeries.X : PowerSeries K) • u = T₀ u :=
    (base_smul_globalSections (PowerSeries K) D.subscheme M.obj PowerSeries.X u).trans
      (globalSectionsSmul_app_top_apply M.obj τ u).symm
  by_contra hn
  have hred (u : Γ(M.obj,⊤)) : q (T₀.range.mkQ u) = 0 := by
    rw [hread]
    change I.subschemeι.pullbackSections M.obj ⊤ u = 0
    exact Classical.not_not.mp (fun hu => hn ⟨u,hu⟩)
  have hTop : (⊤ : Submodule (PowerSeries K) Γ(M.obj,⊤)) ≤
      Ideal.span {(PowerSeries.X : PowerSeries K)} • ⊤ := by
    intro u _
    have hu : u ∈ T₀.range := (Submodule.Quotient.mk_eq_zero T₀.range).mp
      (hq ((hred u).trans (q.map_zero).symm))
    obtain ⟨x,hx⟩ := LinearMap.mem_range.mp hu
    rw [← hx,← hX]
    exact Submodule.smul_mem_smul
      (show (PowerSeries.X : PowerSeries K) ∈ Ideal.span {(PowerSeries.X : PowerSeries K)} from
        Ideal.subset_span rfl)
      (show x ∈ (⊤ : Submodule (PowerSeries K) Γ(M.obj,⊤)) from trivial)
  have hJ : Ideal.span {(PowerSeries.X : PowerSeries K)} ≤ Ring.jacobson (PowerSeries K) := by
    rw [← PowerSeries.maximalIdeal_eq_span_X,← Ideal.jacobson_bot]
    exact maximalIdeal_le_jacobson _
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson _ _ Module.Finite.fg_top hTop hJ
  have hw' : w ∈ (⊥ : Submodule (PowerSeries K) Γ(M.obj,⊤)) := by rw [← hbot]; trivial
  exact hw ((Submodule.mem_bot (PowerSeries K)).mp hw')

end
end EPI.Incidence.Coble.ActualSecondGeometry
