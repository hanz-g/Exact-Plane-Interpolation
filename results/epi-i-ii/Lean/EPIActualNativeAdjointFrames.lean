import EPIActualNativeFrameCoefficient
import EPIActualSmallerOpenPullbackFrame
import EPIActualNativeModuleCommonImage

/-! Identify the true native adjoint on an actual global section and
glue a framed isomorphism. No affine base-change, quasicoherence or
additional public Tau twisting head is required. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualPullbackOpenFrame EPI.ActualSmallerOpenPullbackFrame
open EPI.ActualOpenModuleFrame EPI.ActualNativeFrameCoefficient EPI.ActualModulePointwiseLift
open scoped AlgebraicGeometry

namespace EPI.ActualNativeAdjointFrames
universe u
variable {X Y : Scheme.{u}}

private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf

theorem actual_native_adjoint_on_global_unit (f : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (p : M ⟶ (pushforward f).obj N) (s : Γ(M,⊤)) (t : Γ(N,⊤))
    (ht : Scheme.Modules.Hom.app (X := Y) p ⊤ s = t) :
    ((pullbackUnitIso f).inv ≫ (pullback f).map (M.unitHomEquivTop.symm s)) ≫
      ((pullbackPushforwardAdjunction f).homEquiv M N).symm p =
        N.unitHomEquivTop.symm t := by
  let _ : (SheafOfModules.pushforward.{u} (F := Opens.map f.base)
      f.toRingCatSheafHom).IsRightAdjoint := (pullbackPushforwardAdjunction f).isRightAdjoint
  let L := pullback f
  let R := pushforward f
  let H := pullbackPushforwardAdjunction f
  let c : L.obj (O Y) ⟶ O X := (pullbackUnitIso f).hom
  let v : O Y ⟶ R.obj (O X) :=
    SheafOfModules.unitToPushforwardObjUnit (F := Opens.map f.base) f.toRingCatSheafHom
  let a := M.unitHomEquivTop.symm s
  let b := (H.homEquiv M N).symm p
  let d : O X ⟶ N := (pullbackUnitIso f).inv ≫ L.map a ≫ b
  have hc : H.homEquiv (O Y) (O X) c = v :=
    (congrArg (H.homEquiv (O Y) (O X)) (pullbackUnitIso_hom f)).trans
      (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
        (F := Opens.map f.base) f.toRingCatSheafHom)
  have hd : c ≫ d = L.map a ≫ b := by
    change (pullbackUnitIso f).hom ≫ (pullbackUnitIso f).inv ≫ L.map a ≫ b = _
    exact Iso.hom_inv_id_assoc (pullbackUnitIso f) _
  have e : v ≫ R.map d = a ≫ p :=
    ((congrArg (fun u => u ≫ R.map d) hc).symm.trans
      ((H.homEquiv_naturality_right c d).symm.trans
        ((congrArg (H.homEquiv (O Y) N) hd).trans
          ((H.homEquiv_naturality_left a b).trans
            (congrArg (fun u => a ≫ u) (Equiv.apply_symm_apply _ _))))))
  have hRead := congrArg (fun u : O Y ⟶ R.obj N =>
    Scheme.Modules.Hom.app (X := Y) u ⊤ (1 : Γ(Y,⊤))) e
  have hRead' : Scheme.Modules.Hom.app (X := X) d ⊤ (f.appTop (1 : Γ(Y,⊤))) =
      Scheme.Modules.Hom.app (X := Y) p ⊤ (M.unitHomEquivTop a) := hRead
  have hd' : N.unitHomEquivTop d = t := by
    have hOne : f.appTop (1 : Γ(Y,⊤)) = (1 : Γ(X,⊤)) := (f.appTop).hom.map_one
    exact (congrArg (fun r : Γ(X,⊤) => Scheme.Modules.Hom.app (X := X) d ⊤ r) hOne).symm.trans
      (hRead'.trans ((congrArg (Scheme.Modules.Hom.app (X := Y) p ⊤).hom
        (Equiv.apply_symm_apply _ _)).trans ht))
  have hAnswer : d = N.unitHomEquivTop.symm t :=
    (N.unitHomEquivTop.symm_apply_apply d).symm.trans (congrArg N.unitHomEquivTop.symm hd')
  exact (Category.assoc _ _ _).trans hAnswer

/-- A global section inducing a scalar basis on every actual subopen
of U makes its native unit arrow an isomorphism on U. -/
theorem actual_native_unit_restrict_isIso_of_frame {X : Scheme.{u}}
    (M : X.Modules) (U : X.Opens) (t : Γ(M,⊤))
    (h : ∀ (V : X.Opens) (_ : V ≤ U),
      Function.Bijective (fun r : Γ(X,V) => r • M.presheaf.map V.leTop.op t)) :
    IsIso ((restrictFunctor U.ι).map (M.unitHomEquivTop.symm t)) := by
  let s := M.presheaf.map U.leTop.op t
  let f : O X ⟶ M := M.unitHomEquivTop.symm t
  let eA : O U.toScheme ≅ (O X).restrict U.ι := frameIso (O X) U (1 : Γ(X,U)) (by
    intro V hV
    change Function.Bijective (fun r : Γ(X,V) => r * X.presheaf.map (homOfLE hV).op (1 : Γ(X,U)))
    simp only [map_one,mul_one]
    exact ⟨fun _ _ h => h, fun a => ⟨a,rfl⟩⟩)
  let eB := frameIso M U s (by
    intro V hV
    have hi : homOfLE hV ≫ U.leTop = V.leTop := Subsingleton.elim _ _
    have hRes : M.presheaf.map (homOfLE hV).op s = M.presheaf.map V.leTop.op t := by
      change M.presheaf.map (homOfLE hV).op (M.presheaf.map U.leTop.op t) = _
      rw [← ConcreteCategory.comp_apply,← Functor.map_comp,← op_comp,hi]
    exact (congrArg (fun b : Γ(M,V) => Function.Bijective (fun r : Γ(X,V) => r • b))
      hRes).mpr (h V hV))
  have hf : f.app U (1 : Γ(X,U)) = s :=
    (M.unitHomEquivTop_symm_val_app t U (1 : Γ(X,U))).trans (one_smul _ _)
  have he : eA.hom ≫ (restrictFunctor U.ι).map f = eB.hom :=
    (frameHom_comp_native_restrict_map f U (1 : Γ(X,U))).trans (congrArg (frameHom M U) hf)
  have hEq : eA.inv ≫ eB.hom = (restrictFunctor U.ι).map f :=
    (Iso.inv_comp_eq eA).mpr he.symm
  exact hEq ▸ (inferInstanceAs (IsIso (eA.inv ≫ eB.hom)))

end EPI.ActualNativeAdjointFrames
