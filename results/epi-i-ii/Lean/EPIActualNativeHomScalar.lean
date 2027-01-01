import TauCeti.AlgebraicGeometry.Modules.GlobalSections

/-! The actual native morphism space over a specified scalar map and
its exact linear pullback. Use the existing End module; no new action
instances are registered globally. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualNativeHomScalar
universe u
variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}

abbrev actualNativeHomModule (a : R →+* Γ(X,⊤)) (M N : X.Modules) : Module R (M ⟶ N) :=
  Module.compHom (M ⟶ N) ((N.globalSectionsAction).comp a)

theorem actual_nativeHom_smul (a : R →+* Γ(X,⊤)) {M N : X.Modules} (r : R) (f : M ⟶ N) :
    letI : Module R (M ⟶ N) := actualNativeHomModule a M N
    r • f = f ≫ N.globalSectionsSmul (a r) :=
  rfl

def actualNativeHomPullbackLinear (f : X ⟶ Y) {M N : Y.Modules}
    (a : R →+* Γ(Y,⊤)) (b : R →+* Γ(X,⊤)) (h : f.appTop.hom.comp a = b) :
    letI : Module R (M ⟶ N) := actualNativeHomModule a M N
    letI : Module R ((pullback f).obj M ⟶ (pullback f).obj N) :=
      actualNativeHomModule b ((pullback f).obj M) ((pullback f).obj N)
    (M ⟶ N) →ₗ[R] ((pullback f).obj M ⟶ (pullback f).obj N) := by
  let _ : Module R (M ⟶ N) := actualNativeHomModule a M N
  let _ : Module R ((pullback f).obj M ⟶ (pullback f).obj N) :=
    actualNativeHomModule b ((pullback f).obj M) ((pullback f).obj N)
  refine { (pullback f).mapAddHom with map_smul' := ?_ }
  intro r m
  change (pullback f).map (m ≫ N.globalSectionsSmul (a r)) =
    (pullback f).map m ≫ ((pullback f).obj N).globalSectionsSmul (b r)
  exact ((pullback f).map_comp _ _).trans (congrArg (fun z => (pullback f).map m ≫ z)
    ((pullback_map_globalSectionsSmul f N (a r)).trans
      (congrArg ((pullback f).obj N).globalSectionsSmul (RingHom.congr_fun h r))))

def actualNativeHomMultiplyLinear (a : R →+* Γ(X,⊤)) {M N : X.Modules} (s : Γ(X,⊤)) :
    letI : Module R (M ⟶ N) := actualNativeHomModule a M N
    (M ⟶ N) →ₗ[R] (M ⟶ N) := by
  let _ : Module R (M ⟶ N) := actualNativeHomModule a M N
  refine { Preadditive.rightComp M (N.globalSectionsSmul s) with map_smul' := ?_ }
  intro r m
  change (m ≫ N.globalSectionsSmul (a r)) ≫ N.globalSectionsSmul s =
    (m ≫ N.globalSectionsSmul s) ≫ N.globalSectionsSmul (a r)
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun z => m ≫ z) (globalSectionsSmul_naturality (N.globalSectionsSmul s) (a r))).trans
      (Category.assoc _ _ _).symm)

end EPI.ActualNativeHomScalar
