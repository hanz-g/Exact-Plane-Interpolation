import EPIPaperICommonCoarseCompletedMaps
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.Modules.Tilde.InternalHom
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Flat
import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.FinitePresentation

/-! I, §7.5. Internal Hom of coherent sheaves and its flat pullback. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}

section
/-! I, §7.5. Over each Noetherian affine open the internal Hom of coherent modules is coherent. -/
variable {R : CommRingCat.{u}}

def homSheaf (M N : X.Modules) : X.Modules := (ihom (C:=X.Modules) M).obj N

def homIso {M' N' : X.Modules} (e : M ≅ M') (f : N ≅ N') :
    homSheaf M N ≅ homSheaf M' N' :=
  ((internalHom (C:=X.Modules)).mapIso e.symm.op).app N ≪≫ (ihom M').mapIso f

theorem finite_hom_affine [IsNoetherianRing R] (M N : (Spec R).Modules)
    [M.IsFinitePresentation] [N.IsFinitePresentation] : (homSheaf M N).IsFinitePresentation := by
  let A := moduleSpecΓFunctor.obj M
  let B := moduleSpecΓFunctor.obj N
  have : Module.FinitePresentation R A := M.finitePresentation_moduleSpecΓ
  have : Module.FinitePresentation R B := N.finitePresentation_moduleSpecΓ
  have w : Module.Finite R ((ihom A).obj B) := by
    change Module.Finite R (A ⟶ B)
    exact Module.Finite.equiv (ModuleCat.homLinearEquiv (M:=A) (N:=B) (S:=R)).symm
  have : Module.FinitePresentation R ((ihom A).obj B) := Module.finitePresentation_of_finite R _
  let g : tilde ((ihom A).obj B) ≅ homSheaf M N :=
    (tildeIhomIso A).app B ≪≫ homIso (@asIso _ _ _ _ M.fromTildeΓ
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R:=R) M))
      (@asIso _ _ _ _ N.fromTildeΓ
        (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R:=R) N))
  exact (SheafOfModules.isFinitePresentation (Spec R).ringCatSheaf).prop_of_iso g
    (isFinitePresentation_tilde _)
end

section
/-! I, §7.5. Global coherence and flat pullback of the internal Hom on the coarse family. -/
variable (M N)

def homPullback [M.IsFinitePresentation] (p : Y ⟶ X) [Flat p] :
    (pullback p).obj (homSheaf M N) ≅ homSheaf ((pullback p).obj M) ((pullback p).obj N) :=
  @asIso _ _ _ _ (((pullback p).ihomComparison M).app N) (p.isIso_pullback_ihomComparison_app M N)

theorem finite_hom [IsLocallyNoetherian X] [M.IsFinitePresentation] [N.IsFinitePresentation] :
    (homSheaf M N).IsFinitePresentation := by
  refine isFinitePresentation_of_isFinitePresentation_restrict _ (fun U : X.affineOpens => U.val)
    (iSup_affineOpens_eq_top X) fun U => ?_
  have h := U.property
  have : IsOpenImmersion h.fromSpec := h.isOpenImmersion_fromSpec
  have : IsNoetherianRing Γ(X,U.val) := IsLocallyNoetherian.component_noetherian U
  have := isFinitePresentation_pullback h.fromSpec M
  have := isFinitePresentation_pullback h.fromSpec N
  have c : ((homSheaf M N).restrict h.fromSpec).IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation (Spec Γ(X,U.val)).ringCatSheaf).prop_of_iso
      (((restrictFunctorIsoPullback h.fromSpec).app (homSheaf M N)) ≪≫
        homPullback M N h.fromSpec).symm (finite_hom_affine _ _)
  exact (SheafOfModules.isFinitePresentation U.val.toScheme.ringCatSheaf).prop_of_iso
    (((restrictFunctorComp h.isoSpec.hom h.fromSpec).app _).symm ≪≫
      (restrictFunctorCongr h.isoSpec_hom_fromSpec).app _)
    (isFinitePresentation_restrict h.isoSpec.hom ((homSheaf M N).restrict h.fromSpec))
end

end
end EPI.FastChain.Coarse
