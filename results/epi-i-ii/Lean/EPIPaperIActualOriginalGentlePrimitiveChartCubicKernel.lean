import EPIPaperIActualOriginalGentlePrimitiveChartPoleIndependence
import EPIPaperIActualOriginalGentlePrimitiveChartGenerators
import EPIPaperIActualOriginalGentleDegreeSixNestedRelation
import EPIPaperIActualNativeConormalDegreeSixPolynomial
import EPIPaperIActualNativeWeierstrassMonicKernel
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Exact native integral primitive-chart function ring. The actual unique six labelled
coefficients from y₃² in the actual pole basis give the single cubic kernel; the actual
polynomial coordinate map is surjective with exactly that principal cubic kernel. The
quotient-ring equivalence and its literal polynomial readback are a separate consumer. This does not assert that the semistable chart itself
is affine: its bridge component can be contracted. -/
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

open EPI.Incidence.Coble.OldNodes (star)

variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}




private theorem native_two_variable_nested_eval_surjective
    {R S : Type u} [CommRing R] [CommRing S]
    (c : R →+* S) (x y : S)
    (h : Function.Surjective (MvPolynomial.eval₂Hom c (![x,y] : Fin 2 → S))) :
    Function.Surjective (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom c x) y) := by
  let E := Polynomial.eval₂RingHom (Polynomial.eval₂RingHom c x) y
  let B : R →+* Polynomial (Polynomial R) := Polynomial.C.comp Polynomial.C
  let v : Fin 2 → Polynomial (Polynomial R) :=
    ![Polynomial.C (Polynomial.X : Polynomial R),Polynomial.X]
  have hCoeffs : E.comp B = c := by
    apply RingHom.ext
    intro r
    change (Polynomial.C (Polynomial.C r : Polynomial R) : Polynomial (Polynomial R)).eval₂
      (Polynomial.eval₂RingHom c x) y = c r
    exact (Polynomial.eval₂_C _ _).trans (Polynomial.eval₂_C _ _)
  have hVars : (fun i => E (v i)) = (![x,y] : Fin 2 → S) := by
    funext i
    fin_cases i
    · change (Polynomial.C (Polynomial.X : Polynomial R) : Polynomial (Polynomial R)).eval₂
        (Polynomial.eval₂RingHom c x) y = x
      exact (Polynomial.eval₂_C _ _).trans (Polynomial.eval₂_X _ _)
    · change (Polynomial.X : Polynomial (Polynomial R)).eval₂
        (Polynomial.eval₂RingHom c x) y = y
      exact Polynomial.eval₂_X _ _
  intro r
  obtain ⟨P,hP⟩ := h r
  refine ⟨MvPolynomial.eval₂Hom B v P,?_⟩
  exact (MvPolynomial.map_eval₂Hom B v E P).trans
    ((congrArg (fun s : R →+* S => MvPolynomial.eval₂Hom s (fun i => E (v i)) P) hCoeffs).trans
      ((congrArg (fun g : Fin 2 → S => MvPolynomial.eval₂Hom c g P) hVars).trans hP))

theorem actual_original_gentle_primitive_chart_cubic_kernel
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
      (actualOriginalGentleConormalBundle a h).obj ⊤ z ≠ 0)
    (hf : IsIso (((actualOriginalGentleConormalBundle a h).zeroIdealSheaf z).subschemeι ≫
      baseMap (gentleStrict V t) (diskMap V t)))
    (hI : ((actualOriginalGentleConormalBundle a h).zeroIdealSheaf z).IsRelativeEffectiveCartier
      (baseMap (gentleStrict V t) (diskMap V t)))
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
    let E := Polynomial.eval₂RingHom (Polynomial.eval₂RingHom cU X) Y
    let x₂₂ := native_conormal_power_product M 2 2 x x
    let x₂₃ := native_conormal_power_product M 2 3 x y
    let x₂₂₂ := native_conormal_power_product M 4 2 x₂₂ x
    let b₃ : (Fin 6 → PowerSeries K) → Γ((M.objTensorPow 3).obj,⊤) :=
      fun c => cT (c 0) • tensorPowSection z 3 +
        cT (c 1) • tmulRight M.obj x z + cT (c 2) • y
    let b₄ : (Fin 6 → PowerSeries K) → Γ((M.objTensorPow 4).obj,⊤) :=
      fun c => tmulRight M.obj (b₃ c) z + cT (c 3) • x₂₂
    let b₅ : (Fin 6 → PowerSeries K) → Γ((M.objTensorPow 5).obj,⊤) :=
      fun c => tmulRight M.obj (b₄ c) z + cT (c 4) • x₂₃
    let b₆ : (Fin 6 → PowerSeries K) → Γ((M.objTensorPow 6).obj,⊤) :=
      fun c => tmulRight M.obj (b₅ c) z + cT (c 5) • x₂₂₂
    ∃ c : Fin 6 → PowerSeries K,
      b₆ c = native_conormal_power_product M 3 3 y y ∧ IsUnit (c 5) ∧
      (Y^2 = cU (c 0) + cU (c 1)*X + cU (c 2)*Y + cU (c 3)*X^2 +
        cU (c 4)*(X*Y) + cU (c 5)*X^3) ∧
      let A : Polynomial (PowerSeries K) :=
        Polynomial.C (c 0) + Polynomial.C (c 1)*Polynomial.X +
          Polynomial.C (c 3)*Polynomial.X^2 + Polynomial.C (c 5)*Polynomial.X^3
      let B : Polynomial (PowerSeries K) := Polynomial.C (c 2) + Polynomial.C (c 4)*Polynomial.X
      let F : Polynomial (Polynomial (PowerSeries K)) := Polynomial.X^2 -
        (Polynomial.C B * Polynomial.X + Polynomial.C A)
      RingHom.ker E = Ideal.span {F} ∧ Function.Surjective E := by
  intro D M p U cT cU X Y E x₂₂ x₂₃ x₂₂₂ b₃ b₄ b₅ b₆
  obtain ⟨_,c,hc,hUnit⟩ :=
    actual_original_gentle_degree_six_nested_relation o m g hμ d N hi hs he data z hz hf hI O hO hk x hx y hy
  have hExpansion : b₆ c = native_conormal_power_product M 3 3 y y := hc
  have hRel : Y^2 = cU (c 0) + cU (c 1)*X + cU (c 2)*Y + cU (c 3)*X^2 +
      cU (c 4)*(X*Y) + cU (c 5)*X^3 :=
    actual_native_conormal_degree_six_polynomial_readback M z x y (fun i => cT (c i)) hExpansion
  have hInd : ∀ P Q : Polynomial (PowerSeries K),
      P.eval₂ cU X + Q.eval₂ cU X * Y = 0 → P = 0 ∧ Q = 0 :=
    actual_original_gentle_primitive_chart_pole_independence hμ d N hi hs he data z hz hf O hO hk x hx y hy
  have hSurj : Function.Surjective E :=
    native_two_variable_nested_eval_surjective cU X Y
      (actual_original_gentle_primitive_chart_generators o m g hμ d N hi hs he data z hz hf hI O hO hk x hx y hy)
  refine ⟨c,hExpansion,hUnit,hRel,?_⟩
  intro A B F
  have hKer : RingHom.ker E = Ideal.span {F} :=
    actual_native_weierstrass_monic_kernel_of_pole_independence cU X Y c hRel hInd
  exact ⟨hKer,hSurj⟩

end
end EPI.Incidence.Coble.ActualSecondGeometry
