import EPIPaperIActualOriginalGentleConormalRelativeOriginDivisor
import EPIPaperIActualOriginalGentleCentralConormalHZeroOne
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Cohomology.Spec
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic

/-! Actual central powers of the original gentle conormal. The primitive relative zero divisor restricts to a Cartier rational point, so every successive power adds at most one global section via the native ideal exact sequence. -/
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
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
attribute [local instance] Hartogs.over overClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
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

private theorem native_point_sequence_length_bound
    (k : Type u) [Field k] (A B C P Q : Type u)
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] [AddCommGroup P] [Module k P]
    [AddCommGroup Q] [Module k Q] [Module.Finite k P] [Module.Finite k Q]
    (eA : A ≃ₗ[k] Q) (eB : B ≃ₗ[k] P) (eC : C ≃ₗ[k] k)
    (h : Module.length k B ≤ Module.length k A + Module.length k C) :
    Module.finrank k P ≤ Module.finrank k Q + 1 := by
  rw [eA.length_eq,eB.length_eq,eC.length_eq,Module.length_eq_finrank k P,
    Module.length_eq_finrank k Q,Module.length_eq_finrank k k,Module.finrank_self] at h
  exact_mod_cast h

private theorem native_point_line_power_step
    {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))]
    (L : InvertibleSheaf X) (J : X.IdealSheafData) (hJ : J.IsEffectiveCartier)
    (hClass : mk hJ.toInvertibleSheaf = (mk L)⁻¹)
    [IsIso (J.subschemeι ≫ X ↘ Spec (.of k))] (n : ℕ) :
    Module.finrank k (Cohomology (L.objTensorPow (n+1)).obj 0) ≤
      Module.finrank k (Cohomology (L.objTensorPow n).obj 0) + 1 := by
  let P : InvertibleSheaf X := L.objTensorPow (n+1)
  let Q : InvertibleSheaf X := L.objTensorPow n
  let hFinite : P.obj.IsFiniteType := InvertibleSheaf.isFiniteType_obj P
  let hLocal : P.obj.IsLocallyFree := @AlgebraicGeometry.Scheme.Modules.isLocallyFree_of_isInvertible X P.obj P.property
  let r := J.subschemeι ≫ X ↘ Spec (.of k)
  let _ : IsIso r := inferInstanceAs (IsIso (J.subschemeι ≫ X ↘ Spec (.of k)))
  let _ : J.subscheme.Over (Spec (.of k)) := ⟨r⟩
  let _ : J.subschemeι.IsOver (Spec (.of k)) := ⟨rfl⟩
  let _ : r.IsOver (Spec (.of k)) :=
    inferInstanceAs ((J.subscheme ↘ Spec (.of k)).IsOver (Spec (.of k)))
  let Pj := (InvertibleSheaf.pullback J.subschemeι).obj P
  have hTriv : mk Pj = 1 := calc
    _ = LineBundleClass.pullback r (LineBundleClass.pullback (inv r) (mk Pj)) := by
      rw [LineBundleClass.pullback_comp,IsIso.hom_inv_id,LineBundleClass.pullback_id]
    _ = LineBundleClass.pullback r 1 := congrArg (LineBundleClass.pullback r) (Subsingleton.elim _ _)
    _ = 1 := LineBundleClass.pullback_one _
  let ePj := (mk_eq_mk_iff.mp (hTriv.trans mk_trivial.symm)).some
  let ePoint : Cohomology Pj.obj 0 ≃ₗ[k] k :=
    (cohomologyBaseLinearEquivOfIso k ePj 0).trans
      ((r.cohomologyTrivialBaseLinearEquivOfIsIso k 0).trans
        (cohomologyZeroTrivialSpecLinearEquiv k (.of k)))
  have hC : mk (P.tensorProduct hJ.toInvertibleSheaf) = mk Q := calc
    _ = mk P * mk hJ.toInvertibleSheaf := mk_tensorProduct _ _
    _ = mk L ^ (n+1) * (mk L)⁻¹ :=
      congrArg₂ (· * ·) (mk_objTensorPow L (n+1)) hClass
    _ = mk L ^ n := by rw [pow_succ,mul_assoc,mul_inv_cancel,mul_one]
    _ = _ := (mk_objTensorPow L n).symm
  let e1 : P.obj ⊗ J.sheaf ≅ Q.obj :=
    (InvertibleSheaf.tensorProductObjIso P hJ.toInvertibleSheaf ≪≫
      whiskerLeftIso P.obj (eqToIso hJ.toInvertibleSheaf_obj)).symm ≪≫
      (mk_eq_mk_iff.mp hC).some
  have hIso : IsIso (J.tensorPushforwardSubschemeHom P.obj) :=
    J.isIso_tensorPushforwardSubschemeHom ((InvertibleSheaf.toFiniteLocallyFree X).obj P)
  let e3 := (cohomologyBaseLinearEquivOfIso k
      (asIso (J.tensorPushforwardSubschemeHom P.obj)) 0).trans
    ((J.subschemeι.cohomologyPushforwardBaseLinearEquiv k Pj.obj 0).trans ePoint)
  let S : ShortComplex X.Modules := (ShortComplex.mk _ _ J.sheafι_toPushforwardSubscheme).map
    (tensorLeft P.obj)
  have hS : S.ShortExact :=
    @AlgebraicGeometry.Scheme.IdealSheafData.shortExact_tensor_toPushforwardSubscheme X J P.obj hLocal hFinite
  let e2 : S.X₂ ≅ P.obj := ρ_ P.obj
  let e₁ : S.X₁ ≅ Q.obj := e1
  let E₁ := @Scheme.Modules.cohomologyBaseLinearEquivOfIso k _ X _ S.X₁ Q.obj e₁ 0
  let E₂ := @Scheme.Modules.cohomologyBaseLinearEquivOfIso k _ X _ S.X₂ P.obj e2 0
  have h := Scheme.Modules.length_cohomology_X₂_le_add k hS 0
  have hfP := @Scheme.Modules.finite_cohomology_of_isProper k _ _ X _ _ P.obj
    (InvertibleSheaf.isFinitePresentation_obj P) 0
  have hfQ := @Scheme.Modules.finite_cohomology_of_isProper k _ _ X _ _ Q.obj
    (InvertibleSheaf.isFinitePresentation_obj Q) 0
  exact @native_point_sequence_length_bound k _
    (@Cohomology X S.X₁ 0) (@Cohomology X S.X₂ 0) (@Cohomology X S.X₃ 0)
    (@Cohomology X P.obj 0) (@Cohomology X Q.obj 0)
    (inferInstanceAs (AddCommGroup (@Cohomology X S.X₁ 0)))
    (Scheme.Modules.cohomologyBaseModule k X S.X₁ 0)
    (inferInstanceAs (AddCommGroup (@Cohomology X S.X₂ 0)))
    (Scheme.Modules.cohomologyBaseModule k X S.X₂ 0)
    (inferInstanceAs (AddCommGroup (@Cohomology X S.X₃ 0)))
    (Scheme.Modules.cohomologyBaseModule k X S.X₃ 0)
    (inferInstanceAs (AddCommGroup (@Cohomology X P.obj 0)))
    (Scheme.Modules.cohomologyBaseModule k X P.obj 0)
    (inferInstanceAs (AddCommGroup (@Cohomology X Q.obj 0)))
    (Scheme.Modules.cohomologyBaseModule k X Q.obj 0) hfP hfQ E₁ E₂ e3 h

theorem actual_original_gentle_central_conormal_power_hzero_le
    (o : Old a h) (m : OldNodes.Marking o) (g : Diagram a h ψ θ)
    (hμ : μ ≠ 0) (d : ModifiedFamily.Simultaneous a h)
    (N : SectionCurve.SamePair v f s)
    (hi : IntegralFiber.IntegralPair v f s)
    (hs : SmoothFiber.SmoothProper v 6 s)
    (he : CurveEuler.On (curveMap v 6 s) 0)
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
    (n : ℕ) (hn : 0 < n) :
    let F := gentleStrict V t ⊔ SpecialUnion.special V t
    let _ : F.subscheme.Over (Spec (.of K)) :=
      ⟨F.subschemeι ≫ (alphaActualSecondCenter V t).blowup ↘ Spec (.of K)⟩
    let M := actualOriginalGentleConormalBundle a h
    let L := (InvertibleSheaf.pullback (actualGentleCentralToTotal V t)).obj M
    Module.finrank K Γ((L.objTensorPow n).obj,⊤) ≤ n := by
  intro F overF M L
  let _ : F.subscheme.Over (Spec (.of K)) := overF
  let j := actualGentleCentralToTotal V t
  let p := baseMap (gentleStrict V t) (diskMap V t)
  let c := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))
  obtain ⟨z,hz,_,hI,hIClass,_,_,_⟩ :=
    actual_original_gentle_conormal_relative_origin_divisor o m g hμ d N hi hs he data
  let J := (M.zeroIdealSheaf z).comap j
  have H : IsPullback j (F.subscheme ↘ Spec (.of K)) p c :=
    CurveEuler.central_square (e := rfl) data.central (gentleStrict V t)
  have hJ : J.IsEffectiveCartier := (hI.comap_of_isPullback H).isEffectiveCartier
  have hClass : mk hJ.toInvertibleSheaf = (mk L)⁻¹ := calc
    _ = LineBundleClass.pullback j (mk hI.isEffectiveCartier.toInvertibleSheaf) :=
      (hI.isEffectiveCartier.pullback_mk_toInvertibleSheaf hJ).symm
    _ = LineBundleClass.pullback j ((mk M)⁻¹) := congrArg (LineBundleClass.pullback j) hIClass
    _ = _ := by rw [LineBundleClass.pullback_inv,LineBundleClass.pullback_mk]
  have : IsIso (J.subschemeι ≫ F.subscheme ↘ Spec (.of K)) :=
    (actual_original_gentle_central_zero_scheme o m g data.family z hz).2
  have : IsProper (F.subscheme ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback (P := @IsProper) H data.family.proper
  have h0 : Module.finrank K Γ(L.obj,⊤) = 1 :=
    actual_original_gentle_central_conormal_hzero_one o m g data.family z hz
  have h0' : Module.finrank K (Cohomology L.obj 0) = 1 :=
    (Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections K _).trans h0
  have hPower (k : ℕ) :
      Module.finrank K (Cohomology (L.objTensorPow (k+1)).obj 0) ≤ k+1 := by
    induction k with
    | zero =>
      have h : mk (L.objTensorPow 1) = mk L := by rw [mk_objTensorPow,pow_one]
      exact ((cohomologyBaseLinearEquivOfIso K (mk_eq_mk_iff.mp h).some 0).finrank_eq.trans h0').le
    | succ k ih =>
      exact (native_point_line_power_step L J hJ hClass (k+1)).trans (Nat.add_le_add_right ih 1)
  rw [← Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections K]
  cases n with
  | zero => omega
  | succ n => exact hPower n

end
end EPI.Incidence.Coble.ActualSecondGeometry
