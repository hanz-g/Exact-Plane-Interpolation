import EPIPaperIActualOriginalGentleConormalGenericInjective
import EPIPaperIActualOriginalGentleCentralDetection
import BiranIINativePrincipalClosedSectionsResidue
import BiranIINativeFormalClosedFibreAffine
import EPIActualSurfaceScalars
import EPIPullVanishing
import TauCeti.AlgebraicGeometry.LineBundle.Power

/-! Literal K-linear central restriction after quotient by the true scalar parameter. Separate the actual geometric kernel and injective readback from the R-rank bookkeeping, so there is no simultaneous competing module-instance elaboration. -/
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
open BiranII.NativeFormalClosedFibreAffine BiranII.NativePrincipalClosedSectionsResidue
open BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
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

private abbrev native_bundled_residue_injection (k : Type u) [Field k] (G G₀ : Type u)
    [AddCommGroup G] [AddCommGroup G₀] [Module k G] [Module k G₀]
    (T : G →ₗ[k] G) (j : G → G₀) : Prop :=
  ∃ E : (G ⧸ T.range) →ₗ[k] G₀,
    Function.Injective E ∧ ∀ x : G, E (T.range.mkQ x) = j x

theorem actual_original_gentle_conormal_power_residue_injection
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
    (n : ℕ) :
    let D := gentleStrict V t
    let p := baseMap D (diskMap V t)
    let overK : D.subscheme.Over (Spec (.of K)) := ⟨p ≫ CurveEuler.fieldMap K⟩
    let F := gentleStrict V t ⊔ SpecialUnion.special V t
    let overF : F.subscheme.Over (Spec (.of K)) :=
      ⟨F.subschemeι ≫ (alphaActualSecondCenter V t).blowup ↘ Spec (.of K)⟩
    let M := actualOriginalGentleConormalBundle a h
    let P : D.subscheme.Modules := (M.objTensorPow n).obj
    let j := actualGentleCentralToTotal V t
    let A : F.subscheme.Modules := (Scheme.Modules.pullback j).obj P
    let τ := Hartogs.scalar D.subscheme p (PowerSeries.X : PowerSeries K)
    let T₀ := @nativeActualGroundSectionsMap K (inferInstance : CommRing K) D.subscheme overK P P
      (P.globalSectionsSmul τ)
    let G : Type u := (Scheme.Modules.presheaf P).obj (Opposite.op (⊤ : D.subscheme.Opens))
    let G₀ : Type u := (Scheme.Modules.presheaf A).obj (Opposite.op (⊤ : F.subscheme.Opens))
    let addG : AddCommGroup G :=
      ((Scheme.Modules.presheaf P).obj (Opposite.op (⊤ : D.subscheme.Opens))).str
    let addG₀ : AddCommGroup G₀ :=
      ((Scheme.Modules.presheaf A).obj (Opposite.op (⊤ : F.subscheme.Opens))).str
    let modK : @Module K G (inferInstance : Semiring K) addG.toAddCommMonoid :=
      @AlgebraicGeometry.Scheme.Modules.globalSectionsBaseModule K (inferInstance : CommRing K)
        D.subscheme overK P
    let modK₀ : @Module K G₀ (inferInstance : Semiring K) addG₀.toAddCommMonoid :=
      @AlgebraicGeometry.Scheme.Modules.globalSectionsBaseModule K (inferInstance : CommRing K)
        F.subscheme overF A
    @native_bundled_residue_injection K _ G G₀ addG addG₀ modK modK₀ T₀
      (fun x : G => j.pullbackSections P ⊤ x) := by
  intro D p overK F overF M P j A τ T₀ G G₀ addG addG₀ modK modK₀
  let _ : D.subscheme.Over (Spec (.of (PowerSeries K))) := ⟨p⟩
  let _ : D.subscheme.Over (Spec (.of K)) := overK
  let _ : F.subscheme.Over (Spec (.of K)) := overF
  let _ : AddCommGroup G := addG
  let _ : AddCommGroup G₀ := addG₀
  let _ : @Module K G (inferInstance : Semiring K) addG.toAddCommMonoid := modK
  let _ : @Module K G₀ (inferInstance : Semiring K) addG₀.toAddCommMonoid := modK₀
  let c := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))
  let I := (pullback.fst p c).ker
  let _ : I.subscheme.Over (Spec (.of K)) := ⟨I.subschemeι ≫ p ≫ CurveEuler.fieldMap K⟩
  let _ : I.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : IsProper (D.subscheme ↘ Spec (.of (PowerSeries K))) := data.family.proper
  have : Flat (D.subscheme ↘ Spec (.of (PowerSeries K))) := data.family.flat
  have : IsClosedImmersion c :=
    IsClosedImmersion.spec_of_surjective _ PowerSeries.constantCoeff_surj
  have : IsClosedImmersion j :=
    inferInstanceAs (IsClosedImmersion (inclusion
      (show gentleStrict V t ≤ gentleStrict V t ⊔ SpecialUnion.special V t from le_sup_left)))
  have H : IsPullback j (F.subscheme ↘ Spec (.of K)) p c :=
    (show IsPullback (inclusion (show D ≤ D ⊔ SpecialUnion.special V t from le_sup_left))
      ((D ⊔ SpecialUnion.special V t).subscheme ↘ Spec (.of K))
      (baseMap D (diskMap V t)) (PlaneBase.ofRing (PowerSeries.constantCoeff (R:=K))) from
        CurveEuler.central_square (e := rfl) data.central D)
  have hj : j.ker = c.ker.comap p := ker_eq_comap_of_isPullback c H
  have hI : I = c.ker.comap p :=
    ker_eq_comap_of_isPullback c (IsPullback.of_hasPullback p c)
  have hker : j.ker ≤ I.subschemeι.ker :=
    (hj.trans hI.symm).le.trans I.ker_subschemeι.ge
  let l := IsClosedImmersion.lift j I.subschemeι hker
  have hl : l ≫ j = I.subschemeι := IsClosedImmersion.lift_fac _ _ _
  have hGround : j ≫ D.subscheme ↘ Spec (.of K) = F.subscheme ↘ Spec (.of K) := by
    change j ≫ p ≫ CurveEuler.fieldMap K = _
    rw [← Category.assoc,H.w,Category.assoc,CurveEuler.closed_base,Category.comp_id]
  let _ : j.IsOver (Spec (.of K)) := ⟨hGround⟩
  obtain ⟨q,hq,hread⟩ := actual_native_principal_closed_sections_residue_injection K I P
      (EPI.ExtRow.Thickening.frames_line (M.objTensorPow n)) τ
      (actual_native_DVR_closed_fibre_ideal K)
      (actual_native_DVR_flat_parameter_regular K)
  let Rj : @LinearMap K K (inferInstance : Semiring K) (inferInstance : Semiring K)
      (RingHom.id K) G G₀ addG.toAddCommMonoid addG₀.toAddCommMonoid modK modK₀ := {
    toFun := Hartogs.pullTop j P
    map_add' := map_add (j.pullbackSections P ⊤)
    map_smul' := by
      intro r x
      change Hartogs.pullTop j P (baseRingToGlobalSections K D.subscheme r • x) =
        baseRingToGlobalSections K F.subscheme r • Hartogs.pullTop j P x
      rw [Hartogs.pullTop_smul,Scheme.Hom.appTop_baseRingToGlobalSections] }
  have hTau : j.appTop τ = 0 := calc
    _ = Hartogs.scalar F.subscheme (F.subscheme ↘ Spec (.of K))
        (PowerSeries.constantCoeff (R:=K) PowerSeries.X) :=
      Hartogs.scalar_res (PowerSeries.constantCoeff (R:=K)) j p (F.subscheme ↘ Spec (.of K)) H.w PowerSeries.X
    _ = 0 := by
      rw [PowerSeries.constantCoeff_X]
      unfold Hartogs.scalar
      exact (congrArg (fun z => (F.subscheme ↘ Spec (.of K)).appTop z)
        (map_zero (Scheme.ΓSpecIso (.of K)).inv.hom)).trans
        (map_zero (F.subscheme ↘ Spec (.of K)).appTop.hom)
  have hK : T₀.range = LinearMap.ker Rj := by
    apply le_antisymm
    · intro x hx
      obtain ⟨y,hy⟩ := LinearMap.mem_range.mp hx
      change Rj x = 0
      rw [← hy]
      change Hartogs.pullTop j P ((P.globalSectionsSmul τ).app ⊤ y) = 0
      rw [globalSectionsSmul_app_top_apply,Hartogs.pullTop_smul,hTau,zero_smul]
    · intro x hx
      have hz : j.pullbackSections P ⊤ x = 0 := hx
      have hz' : I.subschemeι.pullbackSections P ⊤ x = 0 := by
        apply (Hartogs.comp_zero l j hl P x).mp
        rw [hz]
        exact (l.pullbackSections _ ⊤).map_zero
      have hqz : q (T₀.range.mkQ x) = 0 := by
        rw [hread]
        change I.subschemeι.pullbackSections P ⊤ x = 0
        exact hz'
      exact (Submodule.Quotient.mk_eq_zero T₀.range).mp
        (hq (hqz.trans (q.map_zero).symm))
  let E := T₀.range.liftQ Rj hK.le
  have hE : Function.Injective E := LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ hK)
  exact ⟨E,hE,fun x => rfl⟩

end
end EPI.Incidence.Coble.ActualSecondGeometry
