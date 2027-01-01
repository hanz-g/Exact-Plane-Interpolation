import EPIPaperIActualOriginalGentleOriginEvaluationKernel

/-! The actual leading monomials in the integral pole filtration of the same gentle curve:
the chosen x₂,y₃ generate at O, hence their products of degrees 4,5,6 generate at the
identical relative Cartier origin. No further choice of section or coordinate. -/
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

def native_conormal_power_product {X : Scheme.{u}} (M : InvertibleSheaf X) (m n : ℕ)
    (x : Γ((M.objTensorPow m).obj,⊤)) (y : Γ((M.objTensorPow n).obj,⊤)) :
    Γ((M.objTensorPow (n+m)).obj,⊤) :=
  (TauCeti.tensorPowAddIso M.obj m n).hom.app ⊤ (tmulRight (M.objTensorPow m).obj y x)

private theorem native_conormal_power_product_nonvanishing
    {X Y : Scheme.{u}} (M : InvertibleSheaf X) (m n : ℕ)
    (O : Y ⟶ X)
    (x : Γ((M.objTensorPow m).obj,⊤)) (y : Γ((M.objTensorPow n).obj,⊤))
    (hx : O ⁻¹ᵁ (M.objTensorPow m).obj.nonvanishingLocus x = ⊤)
    (hy : O ⁻¹ᵁ (M.objTensorPow n).obj.nonvanishingLocus y = ⊤) :
    O ⁻¹ᵁ (M.objTensorPow (n+m)).obj.nonvanishingLocus
      (native_conormal_power_product M m n x y) = ⊤ := by
  have hRead : (M.objTensorPow (n+m)).obj.nonvanishingLocus
      (native_conormal_power_product M m n x y) =
      (M.objTensorPow m).obj.nonvanishingLocus x ⊓ (M.objTensorPow n).obj.nonvanishingLocus y := by
    exact (Scheme.Modules.nonvanishingLocus_hom_app (TauCeti.tensorPowAddIso M.obj m n)
      (tmulRight (M.objTensorPow m).obj y x)).trans
      (Scheme.Modules.nonvanishingLocus_tmulRight x y)
  rw [hRead,Scheme.Hom.preimage_inf,hx,hy,inf_top_eq]

private theorem native_trait_origin_eval_of_generator
    (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of (PowerSeries k))) (O : Spec (.of (PowerSeries k)) ⟶ X)
    (hO : O ≫ p = 𝟙 _)
    (P : InvertibleSheaf X) (x : Γ(P.obj,⊤))
    (hx : O ⁻¹ᵁ P.obj.nonvanishingLocus x = ⊤) :
    Function.Bijective (fun r : PowerSeries k =>
      O.pullbackSections P.obj ⊤ (Hartogs.scalar X p r • x)) := by
  let B : InvertibleSheaf (Spec (.of (PowerSeries k))) := (InvertibleSheaf.pullback O).obj P
  let xO : Γ(B.obj,⊤) := O.pullbackSections P.obj ⊤ x
  have hTop : B.obj.nonvanishingLocus xO = ⊤ := (O.nonvanishingLocus_pullbackSections x).trans hx
  have hComp : p.appTop ≫ O.appTop = 𝟙 _ :=
    (Scheme.Hom.comp_appTop O p).symm.trans
      ((congrArg Scheme.Hom.appTop hO).trans Scheme.Hom.id_appTop)
  have hRead (r : PowerSeries k) :
      O.pullbackSections P.obj ⊤ (Hartogs.scalar X p r • x) =
        (Scheme.ΓSpecIso (.of (PowerSeries k))).inv r • xO := by
    change Hartogs.pullTop O P.obj
      (p.appTop ((Scheme.ΓSpecIso (.of (PowerSeries k))).inv r) • x) = _
    rw [Hartogs.pullTop_smul]
    exact congrArg (fun b : Γ(Spec (.of (PowerSeries k)),⊤) => b • xO)
      (ConcreteCategory.congr_hom hComp ((Scheme.ΓSpecIso (.of (PowerSeries k))).inv r))
  rw [show (fun r : PowerSeries k =>
      O.pullbackSections P.obj ⊤ (Hartogs.scalar X p r • x)) =
      (fun r : PowerSeries k => (Scheme.ΓSpecIso (.of (PowerSeries k))).inv r • xO)
      from funext hRead]
  exact (show Function.Bijective (fun r : Γ(Spec (.of (PowerSeries k)),⊤) => r • xO) from
    ⟨Scheme.Modules.injective_smul_of_le_nonvanishingLocus hTop.ge,
      Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hTop.ge⟩).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (PowerSeries k))).inv)

theorem actual_original_gentle_pole_product_generators
    (data : SmoothingData (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) (gentleJoin a h) (SpecialUnion.special V t) 2)
    (z : Γ((actualOriginalGentleConormalBundle a h).obj,⊤))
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
    let x₂₂ := native_conormal_power_product M 2 2 x x
    let x₂₃ := native_conormal_power_product M 2 3 x y
    let x₂₂₂ := native_conormal_power_product M 4 2 x₂₂ x
    let y₃₃ := native_conormal_power_product M 3 3 y y
    Function.Bijective (fun r : PowerSeries K =>
      O.pullbackSections (M.objTensorPow 4).obj ⊤ (Hartogs.scalar D.subscheme p r • x₂₂)) ∧
    Function.Bijective (fun r : PowerSeries K =>
      O.pullbackSections (M.objTensorPow 5).obj ⊤ (Hartogs.scalar D.subscheme p r • x₂₃)) ∧
    Function.Bijective (fun r : PowerSeries K =>
      O.pullbackSections (M.objTensorPow 6).obj ⊤ (Hartogs.scalar D.subscheme p r • x₂₂₂)) ∧
    Function.Bijective (fun r : PowerSeries K =>
      O.pullbackSections (M.objTensorPow 6).obj ⊤ (Hartogs.scalar D.subscheme p r • y₃₃)) := by
  intro D M p x₂₂ x₂₃ x₂₂₂ y₃₃
  let F := gentleStrict V t ⊔ SpecialUnion.special V t
  let _ : F.subscheme.Over (Spec (.of K)) :=
    ⟨F.subschemeι ≫ (alphaActualSecondCenter V t).blowup ↘ Spec (.of K)⟩
  let j := actualGentleCentralToTotal V t
  let c := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))
  have H : IsPullback j (F.subscheme ↘ Spec (.of K)) p c :=
    CurveEuler.central_square (e := rfl) data.central D
  have hX : O ⁻¹ᵁ (M.objTensorPow 2).obj.nonvanishingLocus x = ⊤ :=
    (O.nonvanishingLocus_pullbackSections x).symm.trans
      (actual_native_trait_origin_generator_of_central K p O j
        (F.subscheme ↘ Spec (.of K)) H (M.zeroIdealSheaf z) hf hO hk (M.objTensorPow 2) x hx).1
  have hY : O ⁻¹ᵁ (M.objTensorPow 3).obj.nonvanishingLocus y = ⊤ :=
    (O.nonvanishingLocus_pullbackSections y).symm.trans
      (actual_native_trait_origin_generator_of_central K p O j
        (F.subscheme ↘ Spec (.of K)) H (M.zeroIdealSheaf z) hf hO hk (M.objTensorPow 3) y hy).1
  have h₂₂ : O ⁻¹ᵁ (M.objTensorPow 4).obj.nonvanishingLocus x₂₂ = ⊤ :=
    native_conormal_power_product_nonvanishing M 2 2 O x x hX hX
  have h₂₃ : O ⁻¹ᵁ (M.objTensorPow 5).obj.nonvanishingLocus x₂₃ = ⊤ :=
    native_conormal_power_product_nonvanishing M 2 3 O x y hX hY
  have h₂₂₂ : O ⁻¹ᵁ (M.objTensorPow 6).obj.nonvanishingLocus x₂₂₂ = ⊤ :=
    native_conormal_power_product_nonvanishing M 4 2 O x₂₂ x h₂₂ hX
  have h₃₃ : O ⁻¹ᵁ (M.objTensorPow 6).obj.nonvanishingLocus y₃₃ = ⊤ :=
    native_conormal_power_product_nonvanishing M 3 3 O y y hY hY
  exact ⟨native_trait_origin_eval_of_generator K p O hO (M.objTensorPow 4) x₂₂ h₂₂,
    native_trait_origin_eval_of_generator K p O hO (M.objTensorPow 5) x₂₃ h₂₃,
    native_trait_origin_eval_of_generator K p O hO (M.objTensorPow 6) x₂₂₂ h₂₂₂,
    native_trait_origin_eval_of_generator K p O hO (M.objTensorPow 6) y₃₃ h₃₃⟩

end
end EPI.Incidence.Coble.ActualSecondGeometry
