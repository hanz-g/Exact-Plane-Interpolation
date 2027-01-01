import EPIPaperIActualOriginalGentleDegreeThreeProjectiveMap
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Group.Units.Equiv

/-! The actual primitive conormal section is an integral generator of its positive power-one
section lattice. This uses its literal nonzero closed reduction and the verified integral rank
one, not a rationally chosen generator. -/
namespace EPI.Incidence.Coble.ActualSecondGeometry
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped AlgebraicGeometry TensorProduct Matrix
open TopologicalSpace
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
attribute [local instance] MvPolynomial.gradedAlgebra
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


private theorem native_powerSeries_rank_one_primitive
    (k : Type u) [Field k] (A : Type u) [AddCommGroup A]
    [Module (PowerSeries k) A] [Module.Free (PowerSeries k) A]
    (hRank : Module.finrank (PowerSeries k) A = 1) (v : A)
    (hPrimitive : ∀ q : A, (PowerSeries.X : PowerSeries k) • q ≠ v) :
    Function.Bijective (fun r : PowerSeries k => r • v) := by
  let _ : StrongRankCondition (PowerSeries k) := commRing_strongRankCondition _
  obtain ⟨E⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hRank
  let c : PowerSeries k := E.symm v
  have hUnit : IsUnit c := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply isUnit_iff_ne_zero.mpr
    intro hc
    obtain ⟨q,hq⟩ := PowerSeries.X_dvd_iff.mpr hc
    have h : v = (PowerSeries.X : PowerSeries k) • E q := calc
      v = E c := (E.apply_symm_apply v).symm
      _ = E (PowerSeries.X * q) := congrArg E hq
      _ = _ := E.map_smul _ _
    exact hPrimitive (E q) h.symm
  obtain ⟨u,hu⟩ := hUnit
  have hMul : Function.Bijective (fun r : PowerSeries k => r * c) := by
    rw [← hu]
    exact u.mulRight_bijective
  have hRead (r : PowerSeries k) : E (r * c) = r • v :=
    (E.map_smul r c).trans (congrArg (fun q : A => r • q) (E.apply_symm_apply v))
  rw [show (fun r : PowerSeries k => r • v) = E ∘ (fun r : PowerSeries k => r * c) from
    funext (fun r => (hRead r).symm)]
  exact E.bijective.comp hMul

theorem actual_original_gentle_primitive_power_one_basis
    (o : Old a h) (m : OldNodes.Marking o) (g : Diagram a h ψ θ)
    (hμ : μ ≠ 0) (d : ModifiedFamily.Simultaneous a h)
    (N : SectionCurve.SamePair v f s)
    (hi : IntegralFiber.IntegralPair v f s)
    (hs : SmoothFiber.SmoothProper v 6 s)
    (he : CurveEuler.On (curveMap v 6 s) 0)
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
    (z : Γ((actualOriginalGentleConormalBundle a h).obj,⊤))
    (hz : (actualGentleCentralToTotal V t).pullbackSections
      (actualOriginalGentleConormalBundle a h).obj ⊤ z ≠ 0) :
    let D := gentleStrict V t
    let _M := actualOriginalGentleConormalBundle a h
    let p := baseMap D (diskMap V t)
    Function.Bijective (fun r : PowerSeries K =>
      Hartogs.scalar D.subscheme p r • tensorPowSection z 1) := by
  intro D M p
  let F := gentleStrict V t ⊔ SpecialUnion.special V t
  let overR : D.subscheme.Over (Spec (.of (PowerSeries K))) := ⟨p⟩
  let _ : D.subscheme.Over (Spec (.of (PowerSeries K))) := overR
  let _ : F.subscheme.Over (Spec (.of K)) :=
    ⟨F.subschemeι ≫ (alphaActualSecondCenter V t).blowup ↘ Spec (.of K)⟩
  let j := actualGentleCentralToTotal V t
  let c := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))
  have H : IsPullback j (F.subscheme ↘ Spec (.of K)) p c :=
    CurveEuler.central_square (e := rfl) data.central D
  let P := M.objTensorPow 1
  let G : Type u := (Scheme.Modules.presheaf P.obj).obj (Opposite.op (⊤ : D.subscheme.Opens))
  let addG : AddCommGroup G :=
    ((Scheme.Modules.presheaf P.obj).obj (Opposite.op (⊤ : D.subscheme.Opens))).str
  let ringR : CommRing (PowerSeries K) := inferInstance
  let modR : @Module (PowerSeries K) G ringR.toCommSemiring.toSemiring addG.toAddCommMonoid :=
    @AlgebraicGeometry.Scheme.Modules.globalSectionsBaseModule (PowerSeries K) ringR D.subscheme overR P.obj
  obtain ⟨_,hFree,hRank,_,_⟩ := actual_original_gentle_conormal_power_integral_residue_iso
    o m g hμ d N hi hs he data 1 (by decide)
  let _ : CommRing (PowerSeries K) := ringR
  let _ : Semiring (PowerSeries K) := ringR.toCommSemiring.toSemiring
  let _ : AddCommGroup G := addG
  let _ : @Module (PowerSeries K) G ringR.toCommSemiring.toSemiring addG.toAddCommMonoid := modR
  let _ : @Module.Free (PowerSeries K) G ringR.toCommSemiring.toSemiring addG.toAddCommMonoid modR := hFree
  let v₁ : G := tensorPowSection z 1
  have hρ : (ρ_ M.obj).hom.app ⊤ v₁ = z :=
    (rightUnitor_hom_app_tmulRight M.obj (1 : Γ(D.subscheme,⊤)) z).trans (one_smul _ _)
  have hZ : j.pullbackSections P.obj ⊤ v₁ ≠ 0 := by
    intro hzero
    have hh := j.pullbackSections_naturality P.obj ⊤ (ρ_ M.obj).hom v₁
    rw [hzero,hρ] at hh
    exact hz (hh.symm.trans (map_zero _))
  let τ := Hartogs.scalar D.subscheme p (PowerSeries.X : PowerSeries K)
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
  have hPrimitive (q : G) : (PowerSeries.X : PowerSeries K) • q ≠ v₁ := by
    intro h
    have hNative : τ • (show Γ(P.obj,⊤) from q) = (show Γ(P.obj,⊤) from v₁) := h
    apply hZ
    calc
      _ = j.pullbackSections P.obj ⊤ (τ • (show Γ(P.obj,⊤) from q)) :=
        congrArg (fun x : Γ(P.obj,⊤) => j.pullbackSections P.obj ⊤ x) hNative.symm
      _ = 0 := by
        change Hartogs.pullTop j P.obj (τ • (show Γ(P.obj,⊤) from q)) = 0
        rw [Hartogs.pullTop_smul,hTau,zero_smul]
  change Function.Bijective (fun r : PowerSeries K => (r • v₁ : G))
  exact native_powerSeries_rank_one_primitive K G hRank v₁ hPrimitive

end
end EPI.Incidence.Coble.ActualSecondGeometry
