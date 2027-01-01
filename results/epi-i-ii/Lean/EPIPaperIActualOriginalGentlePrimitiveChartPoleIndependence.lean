import EPIPaperIActualOriginalGentleOriginGeometricFieldPoint
import EPIPaperIActualOriginalGentleConormalGenericInjective
import EPIPaperIActualNativeConormalLocalFrameAtFieldPoint
import EPIPaperIActualNativeConormalLocalFrameRatioOverlap
import EPIPaperIActualNativeIntegralIntersectionOriginScalars
import EPIPaperIActualNativeEvenOddPolePolynomialIndependence

/-! The exact native primitive chart has independent even/odd pole normal forms.
No extra field point, local z-frame, or curve is chosen in the conclusion. -/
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
open EPI.Incidence.Coble.CurveEuler (curveMap)
open EPI.Incidence.Coble.Thickness (diskMap baseMap)
open EPI.ActualNormalConnecting (conormalBundle overClosed)
open EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry.Scheme.Modules
attribute [local instance] Hartogs.over overClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativePushforwardGlobalSectionsCokernel
open EPI.NativeConormalRatio EPI.NativeCartierSection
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


variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}




theorem actual_original_gentle_primitive_chart_pole_independence
    (hμ : μ ≠ 0) (d : ModifiedFamily.Simultaneous a h)
    (N : SectionCurve.SamePair v f s)
    (hi : IntegralFiber.IntegralPair v f s)
    (hs : SmoothFiber.SmoothProper v 6 s)
    (he : CurveEuler.On (curveMap v 6 s) 0)
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
    (z : Γ((actualOriginalGentleConormalBundle a h).obj,⊤))
    (hz : (actualGentleCentralToTotal V t).pullbackSections
      (actualOriginalGentleConormalBundle a h).obj ⊤ z ≠ 0)
    (hf : IsIso (((actualOriginalGentleConormalBundle a h).zeroIdealSheaf z).subschemeι ≫
      baseMap (gentleStrict V t) (diskMap V t)))
    (O : Spec (.of (PowerSeries K)) ⟶ (gentleStrict V t).subscheme)
    (hO : O ≫ baseMap (gentleStrict V t) (diskMap V t) = 𝟙 _)
    (hk : O.ker = (actualOriginalGentleConormalBundle a h).zeroIdealSheaf z)
    (x : Γ(((actualOriginalGentleConormalBundle a h).objTensorPow 2).obj,⊤))
    (hx : let M := actualOriginalGentleConormalBundle a h
          let j := actualGentleCentralToTotal V t
          let I := M.zeroIdealSheaf z
          let P := M.objTensorPow 2
          (I.comap j).subschemeι.pullbackSections ((Scheme.Modules.pullback j).obj P.obj) ⊤
            (j.pullbackSections P.obj ⊤ x) ≠ 0)
    (y : Γ(((actualOriginalGentleConormalBundle a h).objTensorPow 3).obj,⊤))
    (hy : let M := actualOriginalGentleConormalBundle a h
          let j := actualGentleCentralToTotal V t
          let I := M.zeroIdealSheaf z
          let P := M.objTensorPow 3
          (I.comap j).subschemeι.pullbackSections ((Scheme.Modules.pullback j).obj P.obj) ⊤
            (j.pullbackSections P.obj ⊤ y) ≠ 0) :
    let D := gentleStrict V t
    let M := actualOriginalGentleConormalBundle a h
    let p := baseMap D (diskMap V t)
    let U := M.obj.nonvanishingLocus z
    let cT : PowerSeries K →+* Γ(D.subscheme,⊤) :=
      ((Scheme.ΓSpecIso (.of (PowerSeries K))).inv ≫ p.appTop).hom
    let cU : PowerSeries K →+* Γ(D.subscheme,U) :=
      (D.subscheme.presheaf.map U.leTop.op).hom.comp cT
    let X := native_conormal_power_ratio M z 2 (by decide) x
    let Y := native_conormal_power_ratio M z 3 (by decide) y
    ∀ P Q : Polynomial (PowerSeries K),
      P.eval₂ cU X + Q.eval₂ cU X * Y = 0 → P = 0 ∧ Q = 0 := by
  intro D M p U cT cU X Y P Q hPQ
  obtain ⟨_,_,hIntegral,_,_,_⟩ :=
    actual_original_gentle_conormal_generic_injective a h hμ d N hi hs he data
  let _ : IsIntegral D.subscheme := hIntegral
  have hz₀ : z ≠ 0 := by
    intro hh
    exact hz ((congrArg (fun s : Γ(M.obj,⊤) => (actualGentleCentralToTotal V t).pullbackSections M.obj ⊤ s) hh).trans
      ((actualGentleCentralToTotal V t).pullbackSections M.obj ⊤).map_zero)
  have hU : U ≠ ⊥ := fun hh => hz₀ ((Scheme.Modules.nonvanishingLocus_eq_bot_iff z).mp hh)
  have hU' : Set.Nonempty (U : Set D.subscheme) := by
    by_contra hU'
    exact hU ((Opens.not_nonempty_iff_eq_bot U).mp hU')
  obtain ⟨u,hu⟩ := hU'
  let _ : Nonempty U := ⟨⟨u,hu⟩⟩
  let q := PlaneBase.ofRing (genericMap K) ≫ O
  obtain ⟨hQComp,hZ,hX,hY⟩ :=
    actual_original_gentle_origin_geometric_field_point data z hf O hO hk x hx y hy
  obtain ⟨W₀,hW,e₀,hFrame,a₀,b₀,c₀,ha,hb,hc,hA,hB,hC⟩ :=
    actual_native_conormal_local_frame_at_field_point q M z x y hZ hX hY
  let V₀ := W₀ ⊓ U
  let l : V₀ ⟶ W₀ := homOfLE inf_le_left
  let r : V₀ ⟶ U := homOfLE inf_le_right
  let j : Γ(D.subscheme,W₀) →+* Γ(D.subscheme,V₀) := (D.subscheme.presheaf.map l.op).hom
  let rU : Γ(D.subscheme,U) →+* Γ(D.subscheme,V₀) := (D.subscheme.presheaf.map r.op).hom
  let ε : Γ(D.subscheme,W₀) →+* Geometric K :=
    (q.appLE W₀ ⊤ hW ≫ (Scheme.ΓSpecIso (.of (Geometric K))).hom).hom
  let cW := (D.subscheme.presheaf.map W₀.leTop.op).hom.comp cT
  obtain ⟨hj,hε⟩ := actual_native_integral_intersection_origin_scalars p q (genericMap K) hQComp U W₀ hW
  have hBase : Function.Injective (ε.comp cW) := by
    have hSc : ε.comp cW = genericMap K := hε
    rw [hSc]
    exact generic_inj K
  have hx' : (j a₀)^2 * rU X = j b₀ :=
    actual_native_conormal_local_frame_ratio_overlap M z W₀ e₀ hFrame a₀ ha 2 (by decide) x b₀ hb
  have hy' : (j a₀)^3 * rU Y = j c₀ :=
    actual_native_conormal_local_frame_ratio_overlap M z W₀ e₀ hFrame a₀ ha 3 (by decide) y c₀ hc
  have hScalars : rU.comp cU = j.comp cW := actual_native_intersection_base_scalars p U W₀
  have hLocal := (congrArg rU hPQ).trans (map_zero rU)
  have hEvalP : rU (P.eval₂ cU X) = P.eval₂ (rU.comp cU) (rU X) :=
    Polynomial.hom_eval₂ (p := P) (f := cU) (g := rU) (x := X)
  have hEvalQ : rU (Q.eval₂ cU X) = Q.eval₂ (rU.comp cU) (rU X) :=
    Polynomial.hom_eval₂ (p := Q) (f := cU) (g := rU) (x := X)
  rw [map_add,map_mul,hEvalP,hEvalQ,hScalars] at hLocal
  exact actual_native_even_odd_pole_polynomial_independence_over_base cW j ε hj hBase
    a₀ b₀ c₀ hA hB hC (rU X) (rU Y) hx' hy' P Q hLocal

end
end EPI.Incidence.Coble.ActualSecondGeometry
