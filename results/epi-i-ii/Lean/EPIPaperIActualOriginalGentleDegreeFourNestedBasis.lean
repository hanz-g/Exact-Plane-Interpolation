import EPIPaperIActualNativeOriginAppendIntegralBasis
import EPIPaperIActualOriginalGentlePoleProductGenerators
import EPIPaperIActualOriginalGentleDegreeThreeIntegralBasis

/-! The fixed degree-four integral pole basis on the identical original curve. The coordinate
pair consists of the three actual degree-three coefficients and the actual leading x₂²
coefficient. This avoids variable-degree dependent finite-sum elaboration. -/
namespace EPI.NativeCartierSection
noncomputable section
set_option autoImplicit false
universe u

theorem actual_native_additive_unique_kernel_split
    {A B C R J : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (u : A →+ B) (e : B →+ C) (b : J → A) (s : R → B)
    (hKer : ∀ w, e w = 0 ↔ ∃! q, u q = w)
    (hGen : Function.Bijective (fun r => e (s r)))
    (hB : Function.Bijective b) :
    Function.Bijective (fun q : J × R => u (b q.1) + s q.2) ∧
      ∀ q : J × R, e (u (b q.1) + s q.2) = e (s q.2) :=
  append_of_unique_kernel u e b s hKer hGen hB

end
end EPI.NativeCartierSection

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

theorem actual_original_gentle_degree_four_nested_basis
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
    let x₂₂ := native_conormal_power_product M 2 2 x x
    let b₃ : (Fin 3 → PowerSeries K) → Γ((M.objTensorPow 3).obj,⊤) :=
      fun c => scalar (c 0) • tensorPowSection z 3 +
        scalar (c 1) • tmulRight M.obj x z + scalar (c 2) • y
    let b₄ : ((Fin 3 → PowerSeries K) × PowerSeries K) → Γ((M.objTensorPow 4).obj,⊤) :=
      fun c => tmulRight M.obj (b₃ c.1) z + scalar c.2 • x₂₂
    Function.Bijective b₄ ∧
      ∀ c, O.pullbackSections (M.objTensorPow 4).obj ⊤ (b₄ c) =
        O.pullbackSections (M.objTensorPow 4).obj ⊤ (scalar c.2 • x₂₂) := by
  intro D M p scalar x₂₂ b₃ b₄
  obtain ⟨_,hB₃⟩ := actual_original_gentle_degree_three_integral_basis_on_map_data
    o m g hμ d N hi hs he data z hz hf hI O hO hk x hx y hy
  obtain ⟨hG₄,_,_,_⟩ := actual_original_gentle_pole_product_generators data z hf O hO hk x hx y hy
  let P₃ := M.objTensorPow 3
  let P₄ := M.objTensorPow 4
  let R := PowerSeries K
  let f : Γ(P₃.obj,⊤) →+ Γ(P₄.obj,⊤) := {
    toFun := fun q => tmulRight M.obj q z
    map_zero' := tmulRight_zero M.obj z
    map_add' := fun q r => tmulRight_add M.obj q r z }
  let e₄ : Γ(P₄.obj,⊤) →+ Γ((Scheme.Modules.pullback O).obj P₄.obj,⊤) :=
    (O.pullbackSections P₄.obj ⊤).toAddMonoidHom
  let v₄ : R → Γ(P₄.obj,⊤) := fun r => scalar r • x₂₂
  have hK (q : Γ(P₄.obj,⊤)) : e₄ q = 0 ↔ ∃! a, f a = q :=
    actual_native_cartier_origin_tensor_kernel M P₃ z p O hI.isEffectiveCartier hf hO hk q
  have hGen : Function.Bijective (fun r : R => e₄ (v₄ r)) := hG₄
  have hBasis : Function.Bijective b₃ := hB₃
  change Function.Bijective (fun c : (Fin 3 → R) × R => f (b₃ c.1) + v₄ c.2) ∧
    ∀ c : (Fin 3 → R) × R, e₄ (f (b₃ c.1) + v₄ c.2) = e₄ (v₄ c.2)
  exact actual_native_additive_unique_kernel_split f e₄ b₃ v₄ hK hGen hBasis

end
end EPI.Incidence.Coble.ActualSecondGeometry
