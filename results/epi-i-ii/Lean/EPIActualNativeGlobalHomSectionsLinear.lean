import EPIActualNativeLinearHomGlobalSections
import EPIActualNativeHomRestrictLinear
import EPIActualNativeExplicitScalarTopIso

/-! Actual native global Hom-to-top correspondence linear over the
same explicit coefficient map, without any new module model. -/
noncomputable section
namespace EPI.ActualOpenDualFrame
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativeHomScalar EPI.ActualNativeExplicitScalarTop
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R] {X : Scheme.{u}}

theorem native_global_linear_Hom_sections_actual_top_restrict
    (M N : X.Modules) (f : M ⟶ N) :
    nativeLinearHomModuleSectionsEquiv M N (⊤ : X.Opens)
      (nativeGlobalLinearHomSectionsEquiv M N f) =
      (restrictFunctor (⊤ : X.Opens).ι).map f := by
  let H := nativeLinearHomModuleSheaf M N
  let s := nativeGlobalLinearHomSectionsEquiv M N f
  have h := nativeGlobalLinearHomSectionsEquiv_restrict M N f (⊤ : X.Opens)
  have hi : (⊤ : X.Opens).leTop.op = 𝟙 (op (⊤ : X.Opens)) := Subsingleton.elim _ _
  have hs : H.presheaf.map (⊤ : X.Opens).leTop.op s = s := by
    rw [hi]
    exact ConcreteCategory.congr_hom (H.presheaf.map_id _) s
  change nativeLinearHomModuleSectionsEquiv M N (⊤ : X.Opens)
    (H.presheaf.map (⊤ : X.Opens).leTop.op s) = _ at h
  rw [hs] at h
  exact h

private theorem actual_top_open_scalar (s : Γ(X,⊤)) :
    (⊤ : X.Opens).ι.appTop s = (⊤ : X.Opens).topIso.inv s := by
  have h := actual_open_ι_appTop_readback (⊤ : X.Opens) s
  have hi : (⊤ : X.Opens).leTop.op = 𝟙 (op (⊤ : X.Opens)) := Subsingleton.elim _ _
  rw [hi] at h
  exact h.trans (congrArg (⊤ : X.Opens).topIso.inv
    (ConcreteCategory.congr_hom (X.presheaf.map_id _) s))

def actualNativeGlobalHomSectionsLinearEquiv (a : R →+* Γ(X,⊤)) (M N : X.Modules) :
    letI := actualNativeHomModule a M N
    letI := actualNativeTopModule a (nativeLinearHomModuleSheaf M N)
    (M ⟶ N) ≃ₗ[R] Γ(nativeLinearHomModuleSheaf M N,⊤) := by
  let _ := actualNativeHomModule a M N
  let _ := actualNativeTopModule a (nativeLinearHomModuleSheaf M N)
  let U : X.Opens := ⊤
  let F := restrictFunctor U.ι
  let H := nativeLinearHomModuleSheaf M N
  let e := nativeGlobalLinearHomSectionsEquiv M N
  let _ : F.Additive := Functor.additive_of_iso (restrictFunctorIsoPullback U.ι).symm
  have he (f : M ⟶ N) : (e f : Γ(H,⊤)) = F.map f :=
    native_global_linear_Hom_sections_actual_top_restrict M N f
  refine { toEquiv := e, map_add' := ?_, map_smul' := ?_ }
  · intro f g
    change e (f+g)=e f+e g
    exact (he (f+g)).trans ((F.map_add (f := f) (g := g)).trans
      (congrArg₂ (· + ·) (he f).symm (he g).symm))
  · intro r f
    change e (f ≫ N.globalSectionsSmul (a r)) =
      e f ≫ (N.restrict U.ι).globalSectionsSmul (U.topIso.inv (a r))
    exact (he _).trans ((F.map_comp _ _).trans
      ((congrArg (fun t => F.map f ≫ t)
        (actual_restrict_map_globalSectionsSmul U.ι N (a r))).trans
        ((congrArg (fun s => F.map f ≫ (N.restrict U.ι).globalSectionsSmul s)
          (actual_top_open_scalar (a r))).trans
          (congrArg (fun t => t ≫ (N.restrict U.ι).globalSectionsSmul (U.topIso.inv (a r)))
            (he f).symm))))

theorem actual_native_global_Hom_sections_linear_equiv_apply (a : R →+* Γ(X,⊤))
    (M N : X.Modules) (f : M ⟶ N) :
    actualNativeGlobalHomSectionsLinearEquiv a M N f =
      nativeGlobalLinearHomSectionsEquiv M N f := rfl

end EPI.ActualOpenDualFrame
