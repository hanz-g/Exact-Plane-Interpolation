import EPIPaperIActualOriginalGentleOriginEvaluationKernel
import EPIPaperIActualOriginalGentlePrimitivePowerOneBasis
import Mathlib.Logic.Equiv.Fin.Basic

/-! The same three native sections defining the original |3O| map are an integral basis,
and the same degree-two section completes the degree-two basis. Exact coefficient readback
is expressed as bijectivity of the actual native scalar-sum maps. -/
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


open EPI.NativeCartierSection

private theorem native_origin_split
    {A B C R : Type u} [AddCommGroup B] [AddCommGroup C]
    (u : A → B) (e : B →+ C) (s : R → B)
    (hVan : ∀ q, e (u q) = 0)
    (hKer : ∀ w, e w = 0 ↔ ∃! q, u q = w)
    (hGen : Function.Bijective (fun r => e (s r))) :
    Function.Bijective (fun q : A × R => u q.1 + s q.2) := by
  have hu : Function.Injective u := by
    intro a b h
    obtain ⟨q,_,hq⟩ := (hKer (u b)).mp (hVan b)
    exact (hq a h).trans (hq b rfl).symm
  refine ⟨?_,?_⟩
  · rintro ⟨a,r⟩ ⟨b,t⟩ h
    change u a + s r = u b + s t at h
    have hrt : e (s r) = e (s t) := calc
      _ = e (u a + s r) := by rw [map_add,hVan a,zero_add]
      _ = e (u b + s t) := congrArg e h
      _ = _ := by rw [map_add,hVan b,zero_add]
    have h' : r = t := hGen.1 hrt
    subst t
    exact Prod.ext (hu (add_right_cancel h)) rfl
  · intro w
    obtain ⟨r,hr⟩ := hGen.2 (e w)
    change e (s r) = e w at hr
    have hz : e (w - s r) = 0 := by rw [map_sub,hr,sub_self]
    obtain ⟨q,hq,_⟩ := (hKer _).mp hz
    exact ⟨(q,r),(congrArg (fun w' : B => w' + s r) hq).trans (sub_add_cancel _ _)⟩

private def native_fin_three_coefficients (R : Type u) : (Fin 3 → R) ≃ (R × R) × R where
  toFun c := ((c 0,c 1),c 2)
  invFun q := ![q.1.1,q.1.2,q.2]
  left_inv c := by funext i; fin_cases i <;> rfl
  right_inv q := by rcases q with ⟨⟨r,s⟩,t⟩; rfl

private theorem native_origin_left_tensor_vanishing
    {X Y : Scheme.{u}} (L N : InvertibleSheaf X) (z : Γ(L.obj,⊤))
    (p : X ⟶ Y) (O : Y ⟶ X)
    (hI : (L.zeroIdealSheaf z).IsEffectiveCartier)
    (hf : IsIso ((L.zeroIdealSheaf z).subschemeι ≫ p))
    (hO : O ≫ p = 𝟙 Y) (hk : O.ker = L.zeroIdealSheaf z)
    (q : Γ(N.obj,⊤)) :
    O.pullbackSections (L.obj ⊗ N.obj) ⊤ (tmulRight L.obj q z) = 0 := by
  let I := L.zeroIdealSheaf z
  let Q : X.Modules := L.obj ⊗ N.obj
  obtain ⟨e,he⟩ := actual_native_cartier_section_left_tensor_factor L z hI N.obj
  have hRead : (Hartogs.includeIdeal Q I).app ⊤ (e.hom.app ⊤ q) = tmulRight L.obj q z := by
    rw [← ConcreteCategory.comp_apply,← Scheme.Modules.Hom.comp_app]
    exact (congrArg (fun φ : N.obj ⟶ Q => φ.app ⊤ q) he).trans
      (actual_native_left_section_tensor_app L.obj N.obj z q)
  have hz : I.subschemeι.pullbackSections Q ⊤ (tmulRight L.obj q z) = 0 := by
    rw [← hRead]
    exact Hartogs.include_zero Q I (e.hom.app ⊤ q)
  obtain ⟨r,hr,_⟩ := actual_native_origin_ideal_section_factor I p O hf hO hk
  apply (Hartogs.comp_zero r I.subschemeι hr Q _).mp
  rw [hz]
  exact (r.pullbackSections _ ⊤).map_zero

theorem actual_original_gentle_degree_three_integral_basis_on_map_data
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
    let scalar := Hartogs.scalar D.subscheme p
    Function.Bijective (fun c : Fin 2 → PowerSeries K =>
      scalar (c 0) • tensorPowSection z 2 + scalar (c 1) • x) ∧
    Function.Bijective (fun c : Fin 3 → PowerSeries K =>
      scalar (c 0) • tensorPowSection z 3 +
        scalar (c 1) • tmulRight M.obj x z + scalar (c 2) • y) := by
  intro D M p scalar
  obtain ⟨hKer,hGen₂,hGen₃⟩ :=
    actual_original_gentle_origin_kernel_and_degree_three_generators data z hf hI O hO hk x hx y hy
  have hBasis₁ := actual_original_gentle_primitive_power_one_basis o m g hμ d N hi hs he data z hz
  let R := PowerSeries K
  let P₁ := M.objTensorPow 1
  let P₂ := M.objTensorPow 2
  let P₃ := M.objTensorPow 3
  let v₁ : Γ(P₁.obj,⊤) := tensorPowSection z 1
  let v₂ : Γ(P₂.obj,⊤) := tensorPowSection z 2
  let v₃ : Γ(P₃.obj,⊤) := tensorPowSection z 3
  let b₁ : R → Γ(P₁.obj,⊤) := fun r => scalar r • v₁
  let e₂ : Γ(P₂.obj,⊤) →+ Γ((Scheme.Modules.pullback O).obj P₂.obj,⊤) :=
    (O.pullbackSections P₂.obj ⊤).toAddMonoidHom
  let e₃ : Γ(P₃.obj,⊤) →+ Γ((Scheme.Modules.pullback O).obj P₃.obj,⊤) :=
    (O.pullbackSections P₃.obj ⊤).toAddMonoidHom
  let u₁ : Γ(P₁.obj,⊤) → Γ(P₂.obj,⊤) := fun q => tmulRight M.obj q z
  let u₂ : Γ(P₂.obj,⊤) → Γ(P₃.obj,⊤) := fun q => tmulRight M.obj q z
  let s₂ : R → Γ(P₂.obj,⊤) := fun r => scalar r • x
  let s₃ : R → Γ(P₃.obj,⊤) := fun r => scalar r • y
  have hv₁ (q : Γ(P₁.obj,⊤)) : e₂ (u₁ q) = 0 :=
    native_origin_left_tensor_vanishing M P₁ z p O hI.isEffectiveCartier hf hO hk q
  have hv₂ (q : Γ(P₂.obj,⊤)) : e₃ (u₂ q) = 0 :=
    native_origin_left_tensor_vanishing M P₂ z p O hI.isEffectiveCartier hf hO hk q
  have hK₂ (w : Γ(P₂.obj,⊤)) : e₂ w = 0 ↔ ∃! q, u₁ q = w := hKer 1 w
  have hK₃ (w : Γ(P₃.obj,⊤)) : e₃ w = 0 ↔ ∃! q, u₂ q = w := hKer 2 w
  have hG₂ : Function.Bijective (fun r : R => e₂ (s₂ r)) := hGen₂
  have hG₃ : Function.Bijective (fun r : R => e₃ (s₃ r)) := hGen₃
  have h₂ := native_origin_split u₁ e₂ s₂ hv₁ hK₂ hG₂
  have h₃ := native_origin_split u₂ e₃ s₃ hv₂ hK₃ hG₃
  let b₂ : R × R → Γ(P₂.obj,⊤) := fun q => scalar q.1 • v₂ + scalar q.2 • x
  let b₃ : (R × R) × R → Γ(P₃.obj,⊤) := fun q =>
    scalar q.1.1 • v₃ + scalar q.1.2 • tmulRight M.obj x z + scalar q.2 • y
  have hB₁ : Function.Bijective b₁ := hBasis₁
  have hf₂ : (fun q : Γ(P₁.obj,⊤) × R => u₁ q.1 + s₂ q.2) ∘ Prod.map b₁ id = b₂ := by
    funext q
    change tmulRight M.obj (scalar q.1 • v₁) z + s₂ q.2 = _
    exact congrArg (fun w : Γ(P₂.obj,⊤) => w + s₂ q.2)
      (tmulRight_smul M.obj (scalar q.1) v₁ z)
  have hB₂ : Function.Bijective b₂ := by
    rw [← hf₂]
    exact h₂.comp (hB₁.prodMap Function.bijective_id)
  have hf₃ : (fun q : Γ(P₂.obj,⊤) × R => u₂ q.1 + s₃ q.2) ∘ Prod.map b₂ id = b₃ := by
    funext q
    change tmulRight M.obj (scalar q.1.1 • v₂ + scalar q.1.2 • x) z + s₃ q.2 =
      scalar q.1.1 • v₃ + scalar q.1.2 • tmulRight M.obj x z + s₃ q.2
    have hv23 : tmulRight M.obj v₂ z = v₃ := (tensorPowSection_succ z 2).symm
    rw [tmulRight_add,tmulRight_smul,tmulRight_smul,hv23]
  have hB₃ : Function.Bijective b₃ := by
    rw [← hf₃]
    exact h₃.comp (hB₂.prodMap Function.bijective_id)
  refine ⟨?_,?_⟩
  · change Function.Bijective (fun c : Fin 2 → R => b₂ (c 0,c 1))
    exact hB₂.comp (finTwoArrowEquiv R).bijective
  · change Function.Bijective (fun c : Fin 3 → R => b₃ ((c 0,c 1),c 2))
    exact hB₃.comp (native_fin_three_coefficients R).bijective

end
end EPI.Incidence.Coble.ActualSecondGeometry
