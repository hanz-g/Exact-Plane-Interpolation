import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-! Restriction of actual sheaf morphisms commutes with the natural scalar
action, with the coefficient map on the actual open subschemes. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualOpenDualFrame
universe u

theorem restrictFunctor_map_globalScalar {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (B : Y.Modules) (r : Γ(Y,⊤)) :
    (restrictFunctor f).map (B.globalSectionsSmul r) =
      (B.restrict f).globalSectionsSmul (f.appTop r) := by
  let e := (restrictFunctorIsoPullback f).app B
  have hn :
      (restrictFunctor f).map (B.globalSectionsSmul r) ≫ e.hom =
        e.hom ≫ (pullback f).map (B.globalSectionsSmul r) :=
    (restrictFunctorIsoPullback f).hom.naturality (B.globalSectionsSmul r)
  rw [pullback_map_globalSectionsSmul] at hn
  apply (cancel_mono e.hom).mp
  exact hn.trans (globalSectionsSmul_naturality e.hom (f.appTop r)).symm

/-- Semilinearity on the actual ambient coefficient map of nested opens.
No identification of different sections by dimension is used. -/
theorem restrictProperOpen_nativeHom_postScalar {X : Scheme.{u}} {U V : X.Opens}
    (h : U ≤ V) {A B : V.toScheme.Modules} (φ : A ⟶ B) (r : Γ(X,V)) :
    (restrictFunctor (X.homOfLE h)).map (φ ≫ B.globalSectionsSmul (V.topIso.inv r)) =
      (restrictFunctor (X.homOfLE h)).map φ ≫
        (B.restrict (X.homOfLE h)).globalSectionsSmul
          (U.topIso.inv (X.presheaf.map (homOfLE h).op r)) := by
  rw [(restrictFunctor (X.homOfLE h)).map_comp, restrictFunctor_map_globalScalar,
    Scheme.homOfLE_appTop_topIso_inv]

end EPI.ActualOpenDualFrame
