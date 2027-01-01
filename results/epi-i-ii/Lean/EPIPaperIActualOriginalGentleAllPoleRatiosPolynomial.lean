import EPIPaperIActualNativeConormalLeadingPoleMonomial
import EPIPaperIActualNativeConormalPowerRatioAdd
import EPIPaperIActualOriginalGentlePrimitivePowerOneBasis

/-! Polynomial generation of all native pole ratios on the exact primitive z-chart of the
original gentle total, using the actual origin evaluation kernel and actual chosen x₂,y₃.
This is filtration induction by subtracting one leading pole and uses no dependent
finite-sum basis construction. -/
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




theorem actual_original_gentle_all_pole_ratios_polynomial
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
    let f : Fin 2 → Γ(D.subscheme,U) :=
      ![native_conormal_power_ratio M z 2 (by decide) x,native_conormal_power_ratio M z 3 (by decide) y]
    let E := MvPolynomial.eval₂Hom cU f
    ∀ (n : ℕ) (hn : 0 < n) (w : Γ((M.objTensorPow n).obj,⊤)),
      ∃ F : MvPolynomial (Fin 2) (PowerSeries K),
        E F = native_conormal_power_ratio M z n hn w := by
  intro D M p U cT cU f E n
  let scalar := Hartogs.scalar D.subscheme p
  have hBase := actual_original_gentle_primitive_power_one_basis o m g hμ d N hi hs he data z hz
  obtain ⟨hKer,_,_⟩ :=
    actual_original_gentle_origin_kernel_and_degree_three_generators data z hf hI O hO hk x hx y hy
  let F₀ := gentleStrict V t ⊔ SpecialUnion.special V t
  let _ : F₀.subscheme.Over (Spec (.of K)) :=
    ⟨F₀.subschemeι ≫ (alphaActualSecondCenter V t).blowup ↘ Spec (.of K)⟩
  let j := actualGentleCentralToTotal V t
  let b := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))
  have H : IsPullback j (F₀.subscheme ↘ Spec (.of K)) p b :=
    CurveEuler.central_square (e := rfl) data.central D
  have hX : O ⁻¹ᵁ (M.objTensorPow 2).obj.nonvanishingLocus x = ⊤ :=
    (O.nonvanishingLocus_pullbackSections x).symm.trans
      (actual_native_trait_origin_generator_of_central K p O j
        (F₀.subscheme ↘ Spec (.of K)) H (M.zeroIdealSheaf z) hf hO hk (M.objTensorPow 2) x hx).1
  have hY : O ⁻¹ᵁ (M.objTensorPow 3).obj.nonvanishingLocus y = ⊤ :=
    (O.nonvanishingLocus_pullbackSections y).symm.trans
      (actual_native_trait_origin_generator_of_central K p O j
        (F₀.subscheme ↘ Spec (.of K)) H (M.zeroIdealSheaf z) hf hO hk (M.objTensorPow 3) y hy).1
  have hLeading := actual_native_conormal_leading_pole_monomial M z x y O hX hY cU
  have hComp : p.appTop ≫ O.appTop = 𝟙 _ :=
    (Scheme.Hom.comp_appTop O p).symm.trans
      ((congrArg Scheme.Hom.appTop hO).trans Scheme.Hom.id_appTop)
  have hScalar (r : PowerSeries K) :
      O.appTop (scalar r) = (Scheme.ΓSpecIso (.of (PowerSeries K))).inv r :=
    ConcreteCategory.congr_hom hComp ((Scheme.ΓSpecIso (.of (PowerSeries K))).inv r)
  have hEvalGen (l : ℕ) (w : Γ((M.objTensorPow l).obj,⊤))
      (hw : O ⁻¹ᵁ (M.objTensorPow l).obj.nonvanishingLocus w = ⊤) :
      Function.Surjective (fun r : PowerSeries K =>
        O.pullbackSections (M.objTensorPow l).obj ⊤ (scalar r • w)) := by
    let P := M.objTensorPow l
    let B := (InvertibleSheaf.pullback O).obj P
    let wO : Γ(B.obj,⊤) := O.pullbackSections P.obj ⊤ w
    have hTop : B.obj.nonvanishingLocus wO = ⊤ :=
      (O.nonvanishingLocus_pullbackSections w).trans hw
    intro q
    obtain ⟨r,hr⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hTop.ge q
    obtain ⟨u,hu⟩ := (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of (PowerSeries K))).inv).2 r
    refine ⟨u,?_⟩
    have hRead : O.pullbackSections P.obj ⊤ (scalar u • w) = O.appTop (scalar u) • wO :=
      Hartogs.pullTop_smul O P.obj w (scalar u)
    exact hRead.trans ((congrArg (fun a : Γ(Spec (.of (PowerSeries K)),⊤) => a • wO)
      ((hScalar u).trans hu)).trans hr)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn q
    by_cases h₁ : n = 1
    · subst n
      obtain ⟨r,hr⟩ := hBase.2 q
      have hBaseRead : native_conormal_power_ratio M z 1 (by decide)
          (scalar r • tensorPowSection z 1) = cU r :=
        (actual_native_conormal_power_ratio_scalar M z 1 (by decide) (scalar r)
          (tensorPowSection z 1)).trans
            ((congrArg (fun t : Γ(D.subscheme,U) => cU r * t)
              (actual_native_conormal_power_ratio_one M z 1 (by decide))).trans (mul_one _))
      have hRead := hBaseRead.symm.trans
        (congrArg (fun w : Γ((M.objTensorPow 1).obj,⊤) =>
          native_conormal_power_ratio M z 1 (by decide) w) hr)
      exact ⟨MvPolynomial.C r,(MvPolynomial.eval₂Hom_C cU f r).trans hRead⟩
    have hn₂ : 2 ≤ n := by omega
    obtain ⟨w,hw,F,hF⟩ := hLeading n hn₂
    obtain ⟨r,hr⟩ := hEvalGen n w hw (O.pullbackSections (M.objTensorPow n).obj ⊤ q)
    cases n with
    | zero => omega
    | succ l =>
      let P := M.objTensorPow (l+1)
      have hZero : O.pullbackSections P.obj ⊤ (q - scalar r • w) = 0 :=
        ((O.pullbackSections P.obj ⊤).map_sub q (scalar r • w)).trans (sub_eq_zero.mpr hr.symm)
      obtain ⟨q',hq',_⟩ := (hKer l (q - scalar r • w)).mp hZero
      have hEq : tmulRight M.obj q' z + scalar r • w = q :=
        eq_sub_iff_add_eq.mp hq'
      have hl : 0 < l := by omega
      obtain ⟨G,hG⟩ := ih l (by omega) hl q'
      have hLower : native_conormal_power_ratio M z (l+1) hn
          (tmulRight M.obj q' z + scalar r • w) =
            native_conormal_power_ratio M z l hl q' +
              cU r * native_conormal_power_ratio M z (l+1) hn w :=
        (actual_native_conormal_power_ratio_add M z (l+1) hn
          (tmulRight M.obj q' z) (scalar r • w)).trans
            (congrArg₂ (fun a b : Γ(D.subscheme,U) => a+b)
              (actual_native_conormal_power_ratio_prepend M z l hl q')
              (actual_native_conormal_power_ratio_scalar M z (l+1) hn (scalar r) w))
      have hRead := hLower.symm.trans
        (congrArg (fun w : Γ(P.obj,⊤) =>
          native_conormal_power_ratio M z (l+1) hn w) hEq)
      have hEval :
          E (G + MvPolynomial.C r * F) = E G + cU r * E F := by
        change MvPolynomial.eval₂Hom cU f (G + MvPolynomial.C r * F) =
          MvPolynomial.eval₂Hom cU f G + cU r * MvPolynomial.eval₂Hom cU f F
        simp only [map_add,map_mul,MvPolynomial.eval₂Hom_C]
      exact ⟨G + MvPolynomial.C r * F,hEval.trans
        ((congrArg₂ (fun a b : Γ(D.subscheme,U) => a+b) hG
          (congrArg (fun a : Γ(D.subscheme,U) => cU r * a) hF)).trans hRead)⟩

end
end EPI.Incidence.Coble.ActualSecondGeometry
