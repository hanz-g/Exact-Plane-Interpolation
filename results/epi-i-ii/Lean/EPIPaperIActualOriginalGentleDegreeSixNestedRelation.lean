import EPIPaperIActualOriginalGentleDegreeSixNestedBasis

/-! The six original pole coefficients in the fixed-degree, actual nested integral basis.
The square of the original y₃ has a unique expansion, with unit coefficient of x₂³.
This is the same section-ring Weierstrass relation without variable exponent or dependent
finite-sum elaboration. The six original Fin labels are exposed explicitly. -/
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




private def native_fin_six_nested_coefficients (R : Type u) :
    (Fin 6 → R) ≃ (((Fin 3 → R) × R) × R) × R where
  toFun c := ((((![c 0,c 1,c 2] : Fin 3 → R),c 3),c 4),c 5)
  invFun q := ![q.1.1.1 0,q.1.1.1 1,q.1.1.1 2,q.1.1.2,q.1.2,q.2]
  left_inv c := by
    funext i
    fin_cases i <;> rfl
  right_inv q := by
    rcases q with ⟨⟨⟨a,b⟩,c⟩,d⟩
    apply Prod.ext
    · apply Prod.ext
      · apply Prod.ext
        · funext i
          fin_cases i <;> rfl
        · rfl
      · rfl
    · rfl

theorem actual_original_gentle_degree_six_nested_relation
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
    let y₃₃ := native_conormal_power_product M 3 3 y y
    let b₆flat : (Fin 6 → PowerSeries K) → Γ((M.objTensorPow 6).obj,⊤) :=
      fun c => b₆ ((((![c 0,c 1,c 2] : Fin 3 → PowerSeries K),c 3),c 4),c 5)
    Function.Bijective b₆flat ∧
      ∃ c : Fin 6 → PowerSeries K, b₆flat c = y₃₃ ∧ IsUnit (c 5) := by
  intro D M p scalar x₂₂ x₂₃ x₂₂₂ b₃ b₄ b₅ b₆ y₃₃ b₆flat
  obtain ⟨hB₆,hR₆⟩ := actual_original_gentle_degree_six_nested_basis
    o m g hμ d N hi hs he data z hz hf hI O hO hk x hx y hy
  obtain ⟨_,_,hG₆,hGY₆⟩ := actual_original_gentle_pole_product_generators
    data z hf O hO hk x hx y hy
  let R := PowerSeries K
  let P₆ := M.objTensorPow 6
  have hB₆' : Function.Bijective b₆ := hB₆
  have hFlat : Function.Bijective b₆flat :=
    hB₆'.comp (native_fin_six_nested_coefficients R).bijective
  obtain ⟨c,hc⟩ := hFlat.2 y₃₃
  let q := native_fin_six_nested_coefficients R c
  let a₆ : PowerSeries K := c 5
  have hEval : O.pullbackSections P₆.obj ⊤ y₃₃ =
      O.pullbackSections P₆.obj ⊤ (scalar a₆ • x₂₂₂) :=
    (congrArg (fun x : Γ(P₆.obj,⊤) => O.pullbackSections P₆.obj ⊤ x) hc).symm.trans
      (hR₆ q)
  have hGY₆' : Function.Bijective (fun r : PowerSeries K =>
      O.pullbackSections P₆.obj ⊤ (scalar r • y₃₃)) := hGY₆
  have hGX₆' : Function.Bijective (fun r : PowerSeries K =>
      O.pullbackSections P₆.obj ⊤ (scalar r • x₂₂₂)) := hG₆
  obtain ⟨r,hr⟩ := hGY₆'.2 (O.pullbackSections P₆.obj ⊤ x₂₂₂)
  change O.pullbackSections P₆.obj ⊤ (scalar r • y₃₃) =
    O.pullbackSections P₆.obj ⊤ x₂₂₂ at hr
  have hMul : scalar (r*a₆) = scalar r * scalar a₆ := by
    change p.appTop ((Scheme.ΓSpecIso (.of (PowerSeries K))).inv (r*a₆)) =
      p.appTop ((Scheme.ΓSpecIso (.of (PowerSeries K))).inv r) *
        p.appTop ((Scheme.ΓSpecIso (.of (PowerSeries K))).inv a₆)
    exact (congrArg (fun t : Γ(Spec (.of (PowerSeries K)),⊤) => p.appTop t)
      (map_mul (Scheme.ΓSpecIso (.of (PowerSeries K))).inv.hom r a₆)).trans
      (map_mul p.appTop.hom _ _)
  have hOne : scalar (1 : PowerSeries K) = 1 := by
    change p.appTop ((Scheme.ΓSpecIso (.of (PowerSeries K))).inv 1) = 1
    exact (congrArg (fun t : Γ(Spec (.of (PowerSeries K)),⊤) => p.appTop t)
      (map_one (Scheme.ΓSpecIso (.of (PowerSeries K))).inv.hom)).trans
      (map_one p.appTop.hom)
  have hA :
      O.pullbackSections P₆.obj ⊤ (scalar (r*a₆) • x₂₂₂) =
        O.pullbackSections P₆.obj ⊤ (scalar r • (scalar a₆ • x₂₂₂)) :=
    congrArg (fun x : Γ(P₆.obj,⊤) => O.pullbackSections P₆.obj ⊤ x)
      ((congrArg (fun a : Γ(D.subscheme,⊤) => a • x₂₂₂) hMul).trans (mul_smul _ _ _))
  have hB :
      O.pullbackSections P₆.obj ⊤ (scalar r • (scalar a₆ • x₂₂₂)) =
        O.appTop (scalar r) • O.pullbackSections P₆.obj ⊤ (scalar a₆ • x₂₂₂) :=
    Hartogs.pullTop_smul O P₆.obj (scalar a₆ • x₂₂₂) (scalar r)
  have hC :
      O.appTop (scalar r) • O.pullbackSections P₆.obj ⊤ (scalar a₆ • x₂₂₂) =
        O.appTop (scalar r) • O.pullbackSections P₆.obj ⊤ y₃₃ :=
    congrArg (fun x : Γ((Scheme.Modules.pullback O).obj P₆.obj,⊤) => O.appTop (scalar r) • x)
      hEval.symm
  have hD :
      O.appTop (scalar r) • O.pullbackSections P₆.obj ⊤ y₃₃ =
        O.pullbackSections P₆.obj ⊤ (scalar r • y₃₃) :=
    (Hartogs.pullTop_smul O P₆.obj y₃₃ (scalar r)).symm
  have hInvEval :
      O.pullbackSections P₆.obj ⊤ (scalar (r*a₆) • x₂₂₂) =
        O.pullbackSections P₆.obj ⊤ (scalar r • y₃₃) :=
    Eq.trans hA (Eq.trans hB (Eq.trans hC hD))
  have hOneEval : O.pullbackSections P₆.obj ⊤ (scalar (1 : PowerSeries K) • x₂₂₂) =
      O.pullbackSections P₆.obj ⊤ x₂₂₂ :=
    congrArg (fun x : Γ(P₆.obj,⊤) => O.pullbackSections P₆.obj ⊤ x)
      ((congrArg (fun a : Γ(D.subscheme,⊤) => a • x₂₂₂) hOne).trans (one_smul _ _))
  have hInv : r*a₆ = 1 := hGX₆'.1
    (hInvEval.trans (hr.trans hOneEval.symm))
  exact ⟨hFlat,c,hc,IsUnit.of_mul_eq_one_right r hInv⟩

end
end EPI.Incidence.Coble.ActualSecondGeometry
