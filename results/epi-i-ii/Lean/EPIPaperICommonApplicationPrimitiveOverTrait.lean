import EPIPaperICommonApplicationPrimitivePowerSeries
import EPIPaperIActualOriginalGentleConormalPrimitiveCentral

/-! Obtain a primitive section on a proper flat trait from a nonzero total section, using injectivity of the residue comparison, without surjectivity or any H¹ input. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open ActualSecondGeometry
universe u
attribute [local instance 2100] Field.toCommRing

open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open BiranII.NativeFormalClosedFibreAffine BiranII.NativePrincipalClosedSectionsResidue
open BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
variable {K : Type u} [Field K] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (.of (PowerSeries K))) [IsProper π] [Flat π] (M : InvertibleSheaf Y)
local notation "c₀" => Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))

theorem primitive_on_ideal {w : Γ(M.obj,⊤)} (hw : w ≠ 0) :
    let I := (pullback.fst π c₀).ker
    ∃ z : Γ(M.obj,⊤), I.subschemeι.pullbackSections M.obj ⊤ z ≠ 0 := by
  intro I
  let _ : Y.Over (Spec (.of (PowerSeries K))) := ⟨π⟩
  let _ : Y.Over (Spec (.of K)) := ⟨π ≫ CurveEuler.fieldMap K⟩
  let _ : I.subscheme.Over (Spec (.of K)) := ⟨I.subschemeι ≫ π ≫ CurveEuler.fieldMap K⟩
  let _ : I.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : IsProper (Y ↘ Spec (.of (PowerSeries K))) := ‹IsProper π›
  have : Flat (Y ↘ Spec (.of (PowerSeries K))) := ‹Flat π›
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of (PowerSeries K)))
  have := finite_cohomology_of_isProper (PowerSeries K) M.obj 0
  have : Module.Finite (PowerSeries K) Γ(M.obj,⊤) :=
    Module.Finite.equiv (cohomologyZeroBaseLinearEquiv (PowerSeries K) Y M.obj)
  obtain ⟨u,hu⟩ := primitive_element K w hw
  let τ := baseRingToGlobalSections (PowerSeries K) Y (PowerSeries.X : PowerSeries K)
  let T := nativeActualGroundSectionsMap K (M.obj.globalSectionsSmul τ)
  obtain ⟨q,hq,hr⟩ := actual_native_principal_closed_sections_residue_injection K I M.obj
    (EPI.ExtRow.Thickening.frames_line M) τ
    (actual_native_DVR_closed_fibre_ideal K) (actual_native_DVR_flat_parameter_regular K)
  refine ⟨u,fun h => ?_⟩
  have r : q (T.range.mkQ u) = 0 := (hr u).trans h
  obtain ⟨x,e⟩ := LinearMap.mem_range.mp
    ((Submodule.Quotient.mk_eq_zero T.range).mp (hq (r.trans q.map_zero.symm)))
  exact hu x (((base_smul_globalSections (PowerSeries K) Y M.obj PowerSeries.X x).trans
    (globalSectionsSmul_app_top_apply M.obj τ x).symm).trans e)

end
end EPI.Incidence.Coble.TwoWeights.Applications
