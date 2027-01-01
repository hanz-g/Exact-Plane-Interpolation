import EPIPaperIActualOriginalGentleDegreeFiveNestedBasis

/-! Fixed degree-6 original integral pole basis by exactly one native Cartier multiplication
and the same actual leading x₂³ section. No variable-exponent finite sums. -/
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

theorem actual_original_gentle_degree_six_nested_basis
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
    let x₂₃ := native_conormal_power_product M 2 3 x y
    let x₂₂₂ := native_conormal_power_product M 4 2 x₂₂ x
    let b₃ : (Fin 3 → PowerSeries K) → Γ((M.objTensorPow 3).obj,⊤) :=
      fun c => scalar (c 0) • tensorPowSection z 3 +
        scalar (c 1) • tmulRight M.obj x z + scalar (c 2) • y
    let b₄ : ((Fin 3 → PowerSeries K) × PowerSeries K) → Γ((M.objTensorPow 4).obj,⊤) :=
      fun c => tmulRight M.obj (b₃ c.1) z + scalar c.2 • x₂₂
    let b₅ : (((Fin 3 → PowerSeries K) × PowerSeries K) × PowerSeries K) → Γ((M.objTensorPow 5).obj,⊤) :=
      fun c => tmulRight M.obj (b₄ c.1) z + scalar c.2 • x₂₃
    let b₆ : ((((Fin 3 → PowerSeries K) × PowerSeries K) × PowerSeries K) × PowerSeries K) → Γ((M.objTensorPow 6).obj,⊤) :=
      fun c => tmulRight M.obj (b₅ c.1) z + scalar c.2 • x₂₂₂
    Function.Bijective b₆ ∧
      ∀ c, O.pullbackSections (M.objTensorPow 6).obj ⊤ (b₆ c) =
        O.pullbackSections (M.objTensorPow 6).obj ⊤ (scalar c.2 • x₂₂₂) := by
  intro D M p scalar x₂₂ x₂₃ x₂₂₂ b₃ b₄ b₅ b₆
  obtain ⟨hB,_⟩ := actual_original_gentle_degree_five_nested_basis
    o m g hμ d N hi hs he data z hz hf hI O hO hk x hx y hy
  obtain ⟨_,_,hG,_⟩ := actual_original_gentle_pole_product_generators data z hf O hO hk x hx y hy
  let P := M.objTensorPow 5
  let Q := M.objTensorPow 6
  let R := PowerSeries K
  let f : Γ(P.obj,⊤) →+ Γ(Q.obj,⊤) := {
    toFun := fun q => tmulRight M.obj q z
    map_zero' := tmulRight_zero M.obj z
    map_add' := fun q r => tmulRight_add M.obj q r z }
  let ev : Γ(Q.obj,⊤) →+ Γ((Scheme.Modules.pullback O).obj Q.obj,⊤) :=
    (O.pullbackSections Q.obj ⊤).toAddMonoidHom
  let v : R → Γ(Q.obj,⊤) := fun r => scalar r • x₂₂₂
  have hK (q : Γ(Q.obj,⊤)) : ev q = 0 ↔ ∃! a, f a = q :=
    actual_native_cartier_origin_tensor_kernel M P z p O hI.isEffectiveCartier hf hO hk q
  have hGen : Function.Bijective (fun r : R => ev (v r)) := hG
  have hBasis : Function.Bijective b₅ := hB
  change Function.Bijective (fun c : (((Fin 3 → R) × R) × R) × R => f (b₅ c.1) + v c.2) ∧
    ∀ c : (((Fin 3 → R) × R) × R) × R, ev (f (b₅ c.1) + v c.2) = ev (v c.2)
  exact actual_native_additive_unique_kernel_split f ev b₅ v hK hGen hBasis

end
end EPI.Incidence.Coble.ActualSecondGeometry
