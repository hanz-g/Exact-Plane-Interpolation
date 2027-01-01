import EPIActualNativeHomScalar
import Mathlib.AlgebraicGeometry.Restrict

/-! Actual open restriction is linear for the exact scalar map on
the true open. Canonical restrict-vs-pullback naturality transports
only the operation, not the original morphism type. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualNativeHomScalar
universe u
variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}

theorem actual_restrict_map_globalSectionsSmul (f : X ⟶ Y) [IsOpenImmersion f]
    (M : Y.Modules) (s : Γ(Y,⊤)) :
    (restrictFunctor f).map (M.globalSectionsSmul s) =
      ((restrictFunctor f).obj M).globalSectionsSmul (f.appTop s) := by
  let e := (restrictFunctorIsoPullback f).app M
  have hNat : (restrictFunctor f).map (M.globalSectionsSmul s) ≫ e.hom =
      e.hom ≫ (pullback f).map (M.globalSectionsSmul s) :=
    (restrictFunctorIsoPullback f).hom.naturality (M.globalSectionsSmul s)
  have hP := pullback_map_globalSectionsSmul f M s
  exact (cancel_mono e.hom).mp
    (hNat.trans ((congrArg (fun a => e.hom ≫ a) hP).trans
      (globalSectionsSmul_naturality e.hom (f.appTop s)).symm))

theorem actual_open_ι_appTop_readback (U : Y.Opens) (s : Γ(Y,⊤)) :
    U.ι.appTop s = U.topIso.inv (Y.presheaf.map U.leTop.op s) := by
  let V := U.ι ''ᵁ (⊤ : U.toScheme.Opens)
  let k : V ⟶ U := eqToHom U.ι_image_top
  let i : V ⟶ ⊤ := homOfLE le_top
  have hI : U.topIso.inv = Y.presheaf.map k.op := rfl
  have hC : Y.presheaf.map U.leTop.op ≫ Y.presheaf.map k.op = Y.presheaf.map i.op :=
    (Y.presheaf.map_comp U.leTop.op k.op).symm.trans
      (congrArg Y.presheaf.map (Subsingleton.elim (U.leTop.op ≫ k.op) i.op))
  exact (ConcreteCategory.congr_hom U.ι_appTop s).trans
    ((ConcreteCategory.congr_hom hC.symm s).trans
      (ConcreteCategory.congr_hom hI.symm (Y.presheaf.map U.leTop.op s)))

/-- Native open restriction with its original geometric value, now
linear over any verified compatible coefficient maps. -/
def actualNativeHomRestrictLinear (f : X ⟶ Y) [IsOpenImmersion f] {M N : Y.Modules}
    (a : R →+* Γ(Y,⊤)) (b : R →+* Γ(X,⊤)) (h : f.appTop.hom.comp a = b) :
    letI : Module R (M ⟶ N) := actualNativeHomModule a M N
    letI : Module R ((restrictFunctor f).obj M ⟶ (restrictFunctor f).obj N) :=
      actualNativeHomModule b ((restrictFunctor f).obj M) ((restrictFunctor f).obj N)
    (M ⟶ N) →ₗ[R] ((restrictFunctor f).obj M ⟶ (restrictFunctor f).obj N) := by
  let _ : Module R (M ⟶ N) := actualNativeHomModule a M N
  let _ : Module R ((restrictFunctor f).obj M ⟶ (restrictFunctor f).obj N) :=
    actualNativeHomModule b ((restrictFunctor f).obj M) ((restrictFunctor f).obj N)
  let _ : (restrictFunctor f).Additive := Functor.additive_of_iso (restrictFunctorIsoPullback f).symm
  refine { (restrictFunctor f).mapAddHom with map_smul' := ?_ }
  intro r m
  change (restrictFunctor f).map (m ≫ N.globalSectionsSmul (a r)) =
    (restrictFunctor f).map m ≫ ((restrictFunctor f).obj N).globalSectionsSmul (b r)
  exact ((restrictFunctor f).map_comp _ _).trans
    (congrArg (fun z => (restrictFunctor f).map m ≫ z)
      ((actual_restrict_map_globalSectionsSmul f N (a r)).trans
        (congrArg ((restrictFunctor f).obj N).globalSectionsSmul (RingHom.congr_fun h r))))

theorem actualNativeHomRestrictLinear_apply (f : X ⟶ Y) [IsOpenImmersion f] {M N : Y.Modules}
    (a : R →+* Γ(Y,⊤)) (b : R →+* Γ(X,⊤)) (h : f.appTop.hom.comp a = b) (s : M ⟶ N) :
    actualNativeHomRestrictLinear f a b h s = (restrictFunctor f).map s := rfl

end EPI.ActualNativeHomScalar
