import EPIPaperIActualOriginalGentleConormalPowerIntegralResidueIso
import EPIIdealImage
import BiranIINativeIsoGroundGlobalSections
import EPIPaperIActualOriginalGentleConormalPowerCentralPullbackBound
import BiranIINativePushforwardGlobalSectionsCokernel
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback

/-! Nonzero evaluation in each positive next power on the same original central Cartier origin. The actual ideal-twist kernel has one fewer section. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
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

private theorem native_ideal_evaluation_nonzero
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (P Q : InvertibleSheaf X) (J : X.IdealSheafData)
    (e : P.obj ⊗ J.sheaf ≅ Q.obj)
    (hFin : Module.Finite k Γ(Q.obj,⊤))
    (hDim : Module.finrank k Γ(Q.obj,⊤) < Module.finrank k Γ(P.obj,⊤)) :
    ∃ x : (Scheme.Modules.presheaf P.obj).obj (Opposite.op (⊤ : X.Opens)),
      J.subschemeι.pullbackSections P.obj ⊤ x ≠ 0 := by
  let A : X.Modules := P.obj ⊗ J.sheaf
  let eΓ := BiranII.NativeIsoGroundGlobalSections.nativeActualModuleIsoGroundSections k e
  let _ : Module.Finite k Γ(Q.obj,⊤) := hFin
  let _ : Module.Finite k Γ(A,⊤) := Module.Finite.equiv eΓ.symm
  by_contra hh
  have hVan (x : (Scheme.Modules.presheaf P.obj).obj (Opposite.op (⊤ : X.Opens))) :
      J.subschemeι.pullbackSections P.obj ⊤ x = 0 := by
    by_contra hx
    exact hh ⟨x,hx⟩
  let l := nativeActualGroundSectionsMap k (Hartogs.includeIdeal P.obj J)
  have hl : Function.Surjective l := by
    intro x
    obtain ⟨y,hy,_⟩ := Hartogs.lift_ideal J ((InvertibleSheaf.toFiniteLocallyFree X).obj P) x (hVan x)
    exact ⟨y,hy⟩
  have hLe : Module.finrank k Γ(P.obj,⊤) ≤ Module.finrank k Γ(A,⊤) :=
    LinearMap.finrank_le_finrank_of_surjective hl
  exact (not_lt_of_ge (hLe.trans eΓ.finrank_eq.le)) hDim

theorem actual_original_gentle_conormal_power_origin_central_nonzero
    (o : Old a h) (m : OldNodes.Marking o) (g : Diagram a h ψ θ)
    (hμ : μ ≠ 0) (d : ModifiedFamily.Simultaneous a h)
    (N : SectionCurve.SamePair v f s)
    (hi : IntegralFiber.IntegralPair v f s)
    (hs : SmoothFiber.SmoothProper v 6 s)
    (he : CurveEuler.On (curveMap v 6 s) 0)
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
    (z : (Scheme.Modules.presheaf (actualOriginalGentleConormalBundle a h).obj).obj
      (Opposite.op (⊤ : (gentleStrict V t).subscheme.Opens)))
    (hI : ((actualOriginalGentleConormalBundle a h).zeroIdealSheaf z).IsRelativeEffectiveCartier
      (baseMap (gentleStrict V t) (diskMap V t)))
    (hClass : mk hI.isEffectiveCartier.toInvertibleSheaf =
      (mk (actualOriginalGentleConormalBundle a h))⁻¹)
    (n : ℕ) (hn : 0 < n) :
    let F := gentleStrict V t ⊔ SpecialUnion.special V t
    let M := actualOriginalGentleConormalBundle a h
    let j := actualGentleCentralToTotal V t
    let A : F.subscheme.Modules := (Scheme.Modules.pullback j).obj (M.objTensorPow (n+1)).obj
    let J := (M.zeroIdealSheaf z).comap j
    ∃ x : (Scheme.Modules.presheaf A).obj (Opposite.op (⊤ : F.subscheme.Opens)),
      J.subschemeι.pullbackSections A ⊤ x ≠ 0 := by
  intro F M j A J
  let overF : F.subscheme.Over (Spec (.of K)) :=
    ⟨F.subschemeι ≫ (alphaActualSecondCenter V t).blowup ↘ Spec (.of K)⟩
  let _ : F.subscheme.Over (Spec (.of K)) := overF
  let p := baseMap (gentleStrict V t) (diskMap V t)
  let c := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))
  have H : IsPullback j (F.subscheme ↘ Spec (.of K)) p c :=
    CurveEuler.central_square (e := rfl) data.central (gentleStrict V t)
  have : IsProper (F.subscheme ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback (P := @IsProper) H data.family.proper
  have hJ : J.IsEffectiveCartier := (hI.comap_of_isPullback H).isEffectiveCartier
  let L := (InvertibleSheaf.pullback j).obj M
  let P₀ := (InvertibleSheaf.pullback j).obj (M.objTensorPow (n+1))
  let Q₀ := (InvertibleSheaf.pullback j).obj (M.objTensorPow n)
  have hJClass : mk hJ.toInvertibleSheaf = (mk L)⁻¹ := calc
    _ = LineBundleClass.pullback j (mk hI.isEffectiveCartier.toInvertibleSheaf) :=
      (hI.isEffectiveCartier.pullback_mk_toInvertibleSheaf hJ).symm
    _ = LineBundleClass.pullback j ((mk M)⁻¹) := congrArg (LineBundleClass.pullback j) hClass
    _ = _ := by rw [LineBundleClass.pullback_inv,LineBundleClass.pullback_mk]
  have hPClass : mk P₀ = mk L ^ (n+1) := by
    change mk ((InvertibleSheaf.pullback j).obj (M.objTensorPow (n+1))) = _
    rw [← LineBundleClass.pullback_mk,mk_objTensorPow,LineBundleClass.pullback_pow,
      LineBundleClass.pullback_mk]
  have hQClass : mk Q₀ = mk L ^ n := by
    change mk ((InvertibleSheaf.pullback j).obj (M.objTensorPow n)) = _
    rw [← LineBundleClass.pullback_mk,mk_objTensorPow,LineBundleClass.pullback_pow,
      LineBundleClass.pullback_mk]
  have hC : mk (P₀.tensorProduct hJ.toInvertibleSheaf) = mk Q₀ := calc
    _ = mk P₀ * mk hJ.toInvertibleSheaf := mk_tensorProduct _ _
    _ = mk L ^ (n+1) * (mk L)⁻¹ := congrArg₂ (· * ·) hPClass hJClass
    _ = mk L ^ n := by rw [pow_succ,mul_assoc,mul_inv_cancel,mul_one]
    _ = _ := hQClass.symm
  let e1 : P₀.obj ⊗ J.sheaf ≅ Q₀.obj :=
    (InvertibleSheaf.tensorProductObjIso P₀ hJ.toInvertibleSheaf ≪≫
      whiskerLeftIso P₀.obj (eqToIso hJ.toInvertibleSheaf_obj)).symm ≪≫
      (mk_eq_mk_iff.mp hC).some
  obtain ⟨_,_,_,hDimP,_⟩ := actual_original_gentle_conormal_power_integral_residue_iso
    o m g hμ d N hi hs he data (n+1) (by omega)
  obtain ⟨_,_,_,hDimQ,_⟩ := actual_original_gentle_conormal_power_integral_residue_iso
    o m g hμ d N hi hs he data n hn
  let GP : Type u := (Scheme.Modules.presheaf P₀.obj).obj (Opposite.op (⊤ : F.subscheme.Opens))
  let GQ : Type u := (Scheme.Modules.presheaf Q₀.obj).obj (Opposite.op (⊤ : F.subscheme.Opens))
  let addP : AddCommGroup GP :=
    ((Scheme.Modules.presheaf P₀.obj).obj (Opposite.op (⊤ : F.subscheme.Opens))).str
  let addQ : AddCommGroup GQ :=
    ((Scheme.Modules.presheaf Q₀.obj).obj (Opposite.op (⊤ : F.subscheme.Opens))).str
  let modP : @Module K GP (inferInstance : Semiring K) addP.toAddCommMonoid :=
    @AlgebraicGeometry.Scheme.Modules.globalSectionsBaseModule K (inferInstance : CommRing K)
      F.subscheme overF P₀.obj
  let modQ : @Module K GQ (inferInstance : Semiring K) addQ.toAddCommMonoid :=
    @AlgebraicGeometry.Scheme.Modules.globalSectionsBaseModule K (inferInstance : CommRing K)
      F.subscheme overF Q₀.obj
  have hRankP : @Module.finrank K GP (inferInstance : Semiring K) addP.toAddCommMonoid modP = n+1 := hDimP
  have hRankQ : @Module.finrank K GQ (inferInstance : Semiring K) addQ.toAddCommMonoid modQ = n := hDimQ
  obtain ⟨hFinQ,_⟩ := actual_original_gentle_conormal_power_central_pullback_bound
    o m g hμ d N hi hs he data n hn
  have hDim : @Module.finrank K GQ (inferInstance : Semiring K) addQ.toAddCommMonoid modQ <
      @Module.finrank K GP (inferInstance : Semiring K) addP.toAddCommMonoid modP := by
    rw [hRankQ,hRankP]
    omega
  exact @native_ideal_evaluation_nonzero K _ F.subscheme overF P₀ Q₀ J e1 hFinQ hDim

end
end EPI.Incidence.Coble.ActualSecondGeometry
