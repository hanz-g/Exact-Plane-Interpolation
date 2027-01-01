import EPIPaperIActualOriginalGentleConormalPowerResidueInjection
import EPIPaperIActualOriginalGentleConormalPowerResidueDimension
import EPIPaperIActualOriginalGentleConormalPowerCentralPullbackBound
import EPIPaperIActualOriginalGentleCentralConormalPowerHZeroLe

/-! Every positive power of the actual gentle conormal has a full central residue linear equivalence, with exact representative readback. The geometric injective quotient and the scalar quotient dimension are independent actual parents. -/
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
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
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

private abbrev native_residue_q_dim (k : Type u) [Field k] (G : Type u)
    [AddCommGroup G] [Module k G] (T : G →ₗ[k] G) : ℕ :=
  Module.finrank k (G ⧸ T.range)

private abbrev native_full_central_residue (k : Type u) [Field k] (G G₀ : Type u)
    [AddCommGroup G] [AddCommGroup G₀] [Module k G] [Module k G₀]
    (T : G →ₗ[k] G) (j : G → G₀) (n : ℕ) : Prop :=
  Module.finrank k (G ⧸ T.range) = n ∧ Module.finrank k G₀ = n ∧
    ∃ E : (G ⧸ T.range) ≃ₗ[k] G₀, ∀ x : G, E (T.range.mkQ x) = j x

private theorem native_full_central_residue_of_bounds
    (k : Type u) [Field k] (G G₀ : Type u)
    [AddCommGroup G] [AddCommGroup G₀] [Module k G] [Module k G₀]
    (T : G →ₗ[k] G) (j : G → G₀) (n : ℕ)
    (hLower : n ≤ native_residue_q_dim k G T) (hUpper : Module.finrank k G₀ ≤ n)
    (hFin : Module.Finite k G₀)
    (hI : ∃ E : (G ⧸ T.range) →ₗ[k] G₀, Function.Injective E ∧
      ∀ x : G, E (T.range.mkQ x) = j x) :
    native_full_central_residue k G G₀ T j n := by
  obtain ⟨E,hE,hRead⟩ := hI
  let _ : Module.Finite k G₀ := hFin
  have : Module.Finite k (G ⧸ T.range) := Module.Finite.of_injective E hE
  have hLe : Module.finrank k (G ⧸ T.range) ≤ Module.finrank k G₀ :=
    E.finrank_le_finrank_of_injective hE
  have hDimQ : Module.finrank k (G ⧸ T.range) = n := by
    change n ≤ Module.finrank k (G ⧸ T.range) at hLower
    omega
  have hDimA : Module.finrank k G₀ = n := by omega
  have hEq : Module.finrank k (G ⧸ T.range) = Module.finrank k G₀ :=
    hDimQ.trans hDimA.symm
  have hSurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hEq).mp hE
  exact ⟨hDimQ,hDimA,LinearEquiv.ofBijective E ⟨hE,hSurj⟩,hRead⟩

theorem actual_original_gentle_conormal_power_residue_linearEquiv
    (o : Old a h) (m : OldNodes.Marking o) (g : Diagram a h ψ θ)
    (hμ : μ ≠ 0) (d : ModifiedFamily.Simultaneous a h)
    (N : SectionCurve.SamePair v f s)
    (hi : IntegralFiber.IntegralPair v f s)
    (hs : SmoothFiber.SmoothProper v 6 s)
    (he : CurveEuler.On (curveMap v 6 s) 0)
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
    (n : ℕ) (hn : 0 < n) :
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
    @native_full_central_residue K _ G G₀ addG addG₀ modK modK₀ T₀
      (fun x : G => j.pullbackSections P ⊤ x) n := by
  intro D p overK F overF M P j A τ T₀ G G₀ addG addG₀ modK modK₀
  let _ : D.subscheme.Over (Spec (.of K)) := overK
  let _ : F.subscheme.Over (Spec (.of K)) := overF
  let _ : AddCommGroup G := addG
  let _ : AddCommGroup G₀ := addG₀
  let _ : @Module K G (inferInstance : Semiring K) addG.toAddCommMonoid := modK
  let _ : @Module K G₀ (inferInstance : Semiring K) addG₀.toAddCommMonoid := modK₀
  obtain ⟨_,_,hLower⟩ :=
    actual_original_gentle_conormal_power_global_free_rank_lower hμ d N hi hs he data n
  have hRankEq :=
    actual_original_gentle_conormal_power_residue_dimension hμ d N hi hs he data n
  have hLowerQ : n ≤ @native_residue_q_dim K _ G addG modK T₀ :=
    hLower.trans hRankEq.symm.le
  obtain ⟨hFin₀,hUpper⟩ :=
    actual_original_gentle_conormal_power_central_pullback_bound o m g hμ d N hi hs he data n hn
  exact @native_full_central_residue_of_bounds K _ G G₀ addG addG₀ modK modK₀ T₀
    (fun x : G => j.pullbackSections P ⊤ x) n hLowerQ hUpper hFin₀
    (actual_original_gentle_conormal_power_residue_injection data n)

end
end EPI.Incidence.Coble.ActualSecondGeometry
