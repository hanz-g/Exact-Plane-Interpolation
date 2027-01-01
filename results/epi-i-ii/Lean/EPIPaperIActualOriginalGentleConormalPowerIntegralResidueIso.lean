import EPIPaperIActualOriginalGentleConormalPowerResidueLinearEquiv

/-! Exact integral global section lattices on the original gentle total: mod the true parameter, every central section of each positive tensor power is obtained, with the literal restriction map. -/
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
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
attribute [local instance] Hartogs.over overClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeFormalClosedFibreAffine BiranII.NativePrincipalClosedSectionsResidue
open BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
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

/- The same raw quotient equivalence with all carrier instances bound before elaborating the quotient. -/
private abbrev native_bundled_residue_readback
    (k : Type u) [Field k] (G G₀ : Type u) [AddCommGroup G] [AddCommGroup G₀]
    [Module k G] [Module k G₀] (T : G →ₗ[k] G) (j : G → G₀) : Prop :=
  ∃ e : (G ⧸ T.range) ≃ₗ[k] G₀, ∀ x : G, e (T.range.mkQ x) = j x

theorem actual_original_gentle_conormal_power_integral_residue_iso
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
    let overR : D.subscheme.Over (Spec (.of (PowerSeries K))) := ⟨p⟩
    let overK : D.subscheme.Over (Spec (.of K)) := ⟨p ≫ CurveEuler.fieldMap K⟩
    let F := gentleStrict V t ⊔ SpecialUnion.special V t
    let overF : F.subscheme.Over (Spec (.of K)) :=
      ⟨F.subschemeι ≫ (alphaActualSecondCenter V t).blowup ↘ Spec (.of K)⟩
    let M := actualOriginalGentleConormalBundle a h
    let P : InvertibleSheaf D.subscheme := M.objTensorPow n
    let G : Type u := (Scheme.Modules.presheaf P.obj).obj (Opposite.op (⊤ : D.subscheme.Opens))
    let addGGroup : AddCommGroup G :=
      ((Scheme.Modules.presheaf P.obj).obj (Opposite.op (⊤ : D.subscheme.Opens))).str
    let addG : AddCommMonoid G := addGGroup.toAddCommMonoid
    let modK : @Module K G (inferInstance : Semiring K) addG :=
      @AlgebraicGeometry.Scheme.Modules.globalSectionsBaseModule K (inferInstance : CommRing K) D.subscheme overK P.obj
    let ringR : CommRing (PowerSeries K) := inferInstance
    let modR : @Module (PowerSeries K) G ringR.toCommSemiring.toSemiring addG :=
      @AlgebraicGeometry.Scheme.Modules.globalSectionsBaseModule (PowerSeries K) ringR D.subscheme overR P.obj
    let j := actualGentleCentralToTotal V t
    let P₀ : F.subscheme.Modules := (Scheme.Modules.pullback j).obj P.obj
    let G₀ : Type u := (Scheme.Modules.presheaf P₀).obj (Opposite.op (⊤ : F.subscheme.Opens))
    let addG₀ : AddCommGroup G₀ :=
      ((Scheme.Modules.presheaf P₀).obj (Opposite.op (⊤ : F.subscheme.Opens))).str
    let modK₀ : @Module K G₀ (inferInstance : Semiring K) addG₀.toAddCommMonoid :=
      @AlgebraicGeometry.Scheme.Modules.globalSectionsBaseModule K (inferInstance : CommRing K) F.subscheme overF P₀
    let τ := Hartogs.scalar D.subscheme p (PowerSeries.X : PowerSeries K)
    let T₀ := @nativeActualGroundSectionsMap K (inferInstance : CommRing K) D.subscheme overK
      P.obj P.obj (P.obj.globalSectionsSmul τ)
    @Module.Finite (PowerSeries K) G ringR.toCommSemiring.toSemiring addG modR ∧
      @Module.Free (PowerSeries K) G ringR.toCommSemiring.toSemiring addG modR ∧
      @Module.finrank (PowerSeries K) G ringR.toCommSemiring.toSemiring addG modR = n ∧
      @Module.finrank K G₀ (inferInstance : Semiring K) addG₀.toAddCommMonoid modK₀ = n ∧
      @native_bundled_residue_readback K _ G G₀ addGGroup addG₀ modK modK₀ T₀
        (fun x : G => j.pullbackSections P.obj ⊤ x) := by
  intro D p overR overK F overF M P G addGGroup addG modK ringR modR j P₀ G₀ addG₀ modK₀ τ T₀
  obtain ⟨hFin,hFree,_⟩ :=
    actual_original_gentle_conormal_power_global_free_rank_lower hμ d N hi hs he data n
  have hRankEq :=
    actual_original_gentle_conormal_power_residue_dimension hμ d N hi hs he data n
  obtain ⟨hQ,hA,E,hread⟩ :=
    actual_original_gentle_conormal_power_residue_linearEquiv o m g hμ d N hi hs he data n hn
  have hRank : @Module.finrank (PowerSeries K) G ringR.toCommSemiring.toSemiring addG modR = n :=
    hRankEq.symm.trans hQ
  exact ⟨hFin,hFree,hRank,hA,E,hread⟩

end
end EPI.Incidence.Coble.ActualSecondGeometry
