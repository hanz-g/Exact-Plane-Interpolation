import EPIActualNativeHomScalar

/-! An actual scheme isomorphism induces an injection on the true native linear Hom module for
the same given scalar action. The proof uses only the functorial pullback and its inverse
square. -/
noncomputable section
namespace EPI.ActualNativeHomScalar
open AlgebraicGeometry CategoryTheory Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {X Y : Scheme.{u}}

theorem actual_native_pullback_map_injective_of_iso (f : X ⟶ Y) [IsIso f]
    (M N : Y.Modules) : Function.Injective (fun m : M ⟶ N => (pullback f).map m) := by
  let F := pullback f
  let G := pullback (inv f)
  let e : F ⋙ G ≅ 𝟭 Y.Modules :=
    pullbackComp (inv f) f ≪≫ pullbackCongr (IsIso.inv_hom_id f) ≪≫ pullbackId Y
  intro m n h
  have h' : (F ⋙ G).map m = (F ⋙ G).map n := congrArg G.map h
  have hm : (F ⋙ G).map m ≫ e.hom.app N = e.hom.app M ≫ m := e.hom.naturality m
  have hn : (F ⋙ G).map n ≫ e.hom.app N = e.hom.app M ≫ n := e.hom.naturality n
  exact (cancel_epi (e.hom.app M)).mp
    (hm.symm.trans ((congrArg (fun k => k ≫ e.hom.app N) h').trans hn))

variable {R : Type u} [CommRing R]
theorem actual_native_pullback_Hom_linear_injective_of_iso (f : X ⟶ Y) [IsIso f]
    {M N : Y.Modules} (a : R →+* Γ(Y,⊤)) (b : R →+* Γ(X,⊤)) (h : f.appTop.hom.comp a=b) :
    Function.Injective (actualNativeHomPullbackLinear (M := M) (N := N) f a b h) :=
  actual_native_pullback_map_injective_of_iso f M N

end EPI.ActualNativeHomScalar
