import EPIActualClosedBoundaryOpenPullback
import EPIActualClosedBoundaryCoordinateReadback
import EPISchemeActualIdealTimesModule

/-! For a genuine frame on an actual open, a morphism killed on the
closed subscheme has all its values in the genuine ideal-times-module
presheaf there. The input is actual pullback zero, not a supplied
divisibility or alternative family. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open CategoryTheory.Limits (comp_zero zero_comp)
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.SchemeActualIdealTimesModule
open scoped AlgebraicGeometry

namespace EPI.ActualClosedBoundary
universe u
variable {X Y : Scheme.{u}}

private abbrev O (T : Scheme.{u}) : T.Modules := SheafOfModules.unit T.ringCatSheaf

/-- On the same open and actual pulled-back closed subscheme, vanishing
of the pulled morphism gives an actual ideal coefficient for each value.
No rank or dimension conclusion is built into this statement. -/
theorem pulled_zero_value_mem_actual_ker_product (i : X ⟶ Y) [IsClosedImmersion i]
    {A B : Y.Modules} (a : A ⟶ B) (h : (pullback i).map a = 0)
    (U : Y.Opens) (e : O U.toScheme ≅ B.restrict U.ι) (s : Γ(A,U)) :
    Scheme.Modules.Hom.app (X := Y) a U s ∈ productGenerators i.ker B U := by
  let S := U.toScheme
  let f := morphismRestrict i U
  let aU := (restrictFunctor U.ι).map a
  let s₀ : Γ(A.restrict U.ι,⊤) := (nativeOpenTopLinearEquiv A U).symm s
  let q := (A.restrict U.ι).unitHomEquivTop.symm s₀
  let ψ : O S ⟶ O S := q ≫ aU ≫ e.inv
  have ha : (pullback f).map aU = 0 := pullback_restrict_map_eq_zero i U a h
  have hψ : (pullback f).map ψ = 0 := by
    let F := pullback f
    have hmid : F.map (aU ≫ e.inv) = 0 :=
      (F.map_comp aU e.inv).trans
        ((congrArg (fun t => t ≫ F.map e.inv) ha).trans (zero_comp (f := F.map e.inv)))
    exact (F.map_comp q (aU ≫ e.inv)).trans
      ((congrArg (fun t => F.map q ≫ t) hmid).trans (comp_zero (f := F.map q)))
  let r₀ : Γ(S,⊤) := (O S).unitHomEquivTop ψ
  let r : Γ(Y,U) := U.topIso.hom r₀
  have hr : U.topIso.inv r = r₀ := U.topIso.hom_inv_id_apply r₀
  have hScalar : f.appTop r₀ = 0 := pullback_unit_end_value_zero f ψ hψ
  have hI : r ∈ i.ker.sections U :=
    i.mem_ker_sections_iff.mpr (ambient_scalar_zero_of_restrictTop_zero i U r
      ((congrArg (fun z : Γ(S,⊤) => f.appTop z) hr).trans hScalar))
  let v : Γ(B.restrict U.ι,⊤) := Scheme.Modules.Hom.app (X := S) aU ⊤ s₀
  let w : Γ(O S,⊤) := (1 : Γ(S,⊤))
  let b₀ : Γ(B.restrict U.ι,⊤) := Scheme.Modules.Hom.app (X := S) e.hom ⊤ w
  let E := nativeOpenTopLinearEquiv B U
  let b : Γ(B,U) := E b₀
  have hq : (A.restrict U.ι).unitHomEquivTop q = s₀ :=
    (A.restrict U.ι).unitHomEquivTop.apply_symm_apply s₀
  have hEval : r₀ = Scheme.Modules.Hom.app (X := S) e.inv ⊤ v :=
    (unitHomEquivTop_comp (A.restrict U.ι) q (aU ≫ e.inv)).trans
      (congrArg (fun z : Γ(A.restrict U.ι,⊤) =>
        Scheme.Modules.Hom.app (X := S) e.inv ⊤
          (Scheme.Modules.Hom.app (X := S) aU ⊤ z)) hq)
  have hInv : Scheme.Modules.Hom.app (X := S) e.hom ⊤
      (Scheme.Modules.Hom.app (X := S) e.inv ⊤ v) = v :=
    congrArg (fun (g : B.restrict U.ι ⟶ B.restrict U.ι) =>
      Scheme.Modules.Hom.app (X := S) g ⊤ v) e.inv_hom_id
  have hOne : r₀ • w = (show Γ(O S,⊤) from r₀) := mul_one r₀
  have hVec : v = r₀ • b₀ := hInv.symm.trans
    ((congrArg (fun z : Γ(O S,⊤) => Scheme.Modules.Hom.app (X := S) e.hom ⊤ z) hEval.symm).trans
      ((congrArg (fun z : Γ(O S,⊤) => Scheme.Modules.Hom.app (X := S) e.hom ⊤ z) hOne.symm).trans
        (Scheme.Modules.Hom.app_smul e.hom r₀ w)))
  have hSmul : E (r₀ • b₀) = r • b := by
    have h := E.map_smul r b₀
    change E (U.topIso.inv r • b₀) = r • b at h
    rw [hr] at h
    exact h
  have hAmbient : E v = Scheme.Modules.Hom.app (X := Y) a U s :=
    (nativeOpenTopLinearEquiv_natural a U s₀).trans
      (congrArg (Scheme.Modules.Hom.app (X := Y) a U)
        ((nativeOpenTopLinearEquiv A U).apply_symm_apply s))
  exact ⟨r,hI,b,hSmul.symm.trans ((congrArg E hVec.symm).trans hAmbient)⟩

/-- The originally named ideal and its actual closed subscheme inclusion
specialize the same closed-immersion result. -/
theorem pulled_zero_value_mem_actual_product (I : Y.IdealSheafData)
    {A B : Y.Modules} (a : A ⟶ B) (h : (pullback I.subschemeι).map a = 0)
    (U : Y.Opens) (e : O U.toScheme ≅ B.restrict U.ι) (s : Γ(A,U)) :
    Scheme.Modules.Hom.app (X := Y) a U s ∈ productGenerators I B U := by
  have hh := pulled_zero_value_mem_actual_ker_product I.subschemeι a h U e s
  rw [Scheme.IdealSheafData.ker_subschemeι] at hh
  exact hh

end EPI.ActualClosedBoundary
