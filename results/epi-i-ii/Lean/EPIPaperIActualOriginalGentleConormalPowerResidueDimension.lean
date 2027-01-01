import EPIPaperIActualOriginalGentleConormalPowerGlobalFreeRankLower
import EPIPowerSeriesFreeResidue
import EPIActualSpecGlobalScalar
import EPIActualSurfaceScalars
import BiranIINativePushforwardGlobalSectionsCokernel

/-! The true original scalar quotient has K-dimension equal to the native free rank over the power-series trait. Keep its K quotient type separate from the explicit R rank, and compare exact scalar actions. -/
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
open EPI.Incidence.Coble.ModifiedCentre (gentleStrict Old)
open EPI.Incidence.Coble.RulingPoint (Diagram)
open EPI.Incidence.Coble.CurveEuler (curveMap)
open EPI.Incidence.Coble.Thickness (diskMap baseMap)
open EPI.ActualNormalConnecting (conormalBundle overClosed)
open EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry.Scheme.Modules
attribute [local instance] Hartogs.over overClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativePushforwardGlobalSectionsCokernel
open EPI.ActualSpecGlobalScalar
universe u
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {μ : Geometric K} {V : Cover T (μ • s)}
variable {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

attribute [local instance] CurveEuler.groundOver
open EPI.Incidence.Coble.SpecialUnion (oldIdeal gentleJoin special)
open EPI.Incidence.Coble.Thickness (SmoothingData)

open EPI.Incidence.Coble.OldNodes (star)

variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}

private abbrev native_parameter_quotient_dim (k : Type u) [Field k] (G : Type u)
    [AddCommGroup G] [Module k G] (T : G →ₗ[k] G) : ℕ :=
  Module.finrank k (G ⧸ T.range)

theorem actual_original_gentle_conormal_power_residue_dimension
    (hμ : μ ≠ 0) (d : ModifiedFamily.Simultaneous a h)
    (N : SectionCurve.SamePair v f s)
    (hi : IntegralFiber.IntegralPair v f s)
    (hs : SmoothFiber.SmoothProper v 6 s)
    (he : CurveEuler.On (curveMap v 6 s) 0)
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
    (n : ℕ) :
    let D := gentleStrict V t
    let p := baseMap D (diskMap V t)
    let overK : D.subscheme.Over (Spec (.of K)) := ⟨p ≫ CurveEuler.fieldMap K⟩
    let M := actualOriginalGentleConormalBundle a h
    let P : D.subscheme.Modules := (M.objTensorPow n).obj
    let τ := Hartogs.scalar D.subscheme p (PowerSeries.X : PowerSeries K)
    let T₀ := @nativeActualGroundSectionsMap K (inferInstance : CommRing K) D.subscheme overK P P
      (P.globalSectionsSmul τ)
    let G : Type u := (Scheme.Modules.presheaf P).obj (Opposite.op (⊤ : D.subscheme.Opens))
    let addGGroup : AddCommGroup G :=
      ((Scheme.Modules.presheaf P).obj (Opposite.op (⊤ : D.subscheme.Opens))).str
    let addG := addGGroup.toAddCommMonoid
    let modK : @Module K G (inferInstance : Semiring K) addG :=
      @AlgebraicGeometry.Scheme.Modules.globalSectionsBaseModule K (inferInstance : CommRing K) D.subscheme overK P
    let overR : D.subscheme.Over (Spec (.of (PowerSeries K))) := ⟨p⟩
    let ringR : CommRing (PowerSeries K) := inferInstance
    let modR : @Module (PowerSeries K) G ringR.toCommSemiring.toSemiring addG :=
      @AlgebraicGeometry.Scheme.Modules.globalSectionsBaseModule (PowerSeries K) ringR D.subscheme overR P
    let dimK := @native_parameter_quotient_dim K _ G addGGroup modK T₀
    dimK = @Module.finrank (PowerSeries K) G ringR.toCommSemiring.toSemiring addG modR := by
  intro D p overK M P τ T₀ G addGGroup addG modK overR ringR modR dimK
  let _ : D.subscheme.Over (Spec (.of K)) := overK
  let _ : D.subscheme.Over (Spec (.of (PowerSeries K))) := overR
  let _ : CommRing (PowerSeries K) := ringR
  let _ : Semiring (PowerSeries K) := ringR.toCommSemiring.toSemiring
  let _ : AddCommGroup G := addGGroup
  let _ : @Module K G (inferInstance : Semiring K) addG := modK
  let _ : @Module (PowerSeries K) G ringR.toCommSemiring.toSemiring addG := modR
  obtain ⟨hFin,hFree,_⟩ :=
    actual_original_gentle_conormal_power_global_free_rank_lower hμ d N hi hs he data n
  have hX (x : G) : (PowerSeries.X : PowerSeries K) • x = T₀ x :=
    (base_smul_globalSections (PowerSeries K) D.subscheme P PowerSeries.X x).trans
      (globalSectionsSmul_app_top_apply P τ x).symm
  have hC (r : K) (x : G) : PowerSeries.C r • x = r • x := by
    have e : baseRingToGlobalSections (PowerSeries K) D.subscheme (PowerSeries.C r) =
        baseRingToGlobalSections K D.subscheme r :=
      RingHom.congr_fun (coefficient_comp p (PowerSeries.C : K →+* PowerSeries K)) r
    exact (base_smul_globalSections (PowerSeries K) D.subscheme P (PowerSeries.C r) x).trans
      ((congrArg (fun z : Γ(D.subscheme,⊤) => z • x) e).trans
        (base_smul_globalSections K D.subscheme P r x).symm)
  exact @EPI.PowerSeriesFreeResidue.finrank_quotient_X_range_eq K _ G addGGroup
    modK modR hFree hFin T₀ hC hX

end
end EPI.Incidence.Coble.ActualSecondGeometry
