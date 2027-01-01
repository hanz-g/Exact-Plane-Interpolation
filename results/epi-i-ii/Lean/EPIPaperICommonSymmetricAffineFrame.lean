import EPIPaperICommonSymmetricQuotient

/-! Binary coordinates as an actual local trivialization of the twisted symmetric power on an affine open. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {D V W T : X.Modules} [V.IsQuasicoherent] [W.IsQuasicoherent]
variable {U O : X.Opens} {m : ℕ}

structure LineFrame (T : X.Modules) (U : X.Opens) where
  section₀ : Γ(T,U)
  frame : ∀ (Z : X.Opens) (i : Z ⟶ U),
    Function.Bijective fun r : Γ(X,Z) => r • T.presheaf.map i.op section₀

abbrev Pair (V : X.Modules) (U : X.Opens) :=
  Module.Basis Bool Γ(X,U) ((sectionsFunctor U).obj V)

def twistFrame (F : X.Modules) (e : LineFrame T U) :
    Γ(F,U) ≃ₗ[Γ(X,U)] Γ(F ⊗ T,U) :=
  LinearEquiv.ofBijective (tmulRight F (L:=T) (U:=U) e.section₀)
    (bijective_tmulRight F _ e.frame)

def frame (V : X.Modules) [V.IsQuasicoherent] (h : IsAffineOpen U)
    (e : LineFrame T U) (m : ℕ) :
    ((sectionsFunctor U).obj V).symmetricPower m ≃ₗ[Γ(X,U)] Γ(symPow V m ⊗ T,U) :=
  (V.symmetricPowerSectionsIso h m).toLinearEquiv.trans (twistFrame (symPow V m) e)

def localForm (h : IsAffineOpen U) (b : Pair V U) (e : LineFrame T U) (m : ℕ) :
    (Fin (m+1) → Γ(X,U)) ≃ₗ[Γ(X,U)] Γ(symPow V m ⊗ T,U) :=
  (write b m).trans (frame V h e m)

theorem frame_eq (h : IsAffineOpen U) (e : LineFrame T U) (m : ℕ)
    (x : ((sectionsFunctor U).obj V).symmetricPower m) :
    frame V h e m x = tmulRight (symPow V m) (L:=T) (U:=U) e.section₀
      (show Γ(symPow V m,U) from (V.symmetricPowerSectionsIso h m).hom x) := rfl

theorem frame_map (g : V ⟶ W) (h : IsAffineOpen U) (e : LineFrame T U) (m : ℕ)
    (x : ((sectionsFunctor U).obj V).symmetricPower m) :
    ((nativeSymMap g m) ▷ T).app U (frame V h e m x) =
      frame W h e m (ModuleCat.symmetricPower.map ((sectionsFunctor U).map g) m x) := by
  rw [frame_eq,frame_eq,whiskerRight_app_tmulRight]
  exact congrArg (fun z : Γ(symPow W m,U) => tmulRight (symPow W m) (L:=T) (U:=U) e.section₀ z)
    (ConcreteCategory.congr_hom (V.symmetricPowerSectionsIso_hom_naturality g h m) x).symm

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
