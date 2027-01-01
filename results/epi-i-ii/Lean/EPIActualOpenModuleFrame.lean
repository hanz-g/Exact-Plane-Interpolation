import TauCeti.AlgebraicGeometry.Modules.Sections

/-! A rank-one frame on the actual open subscheme, using only the pinned
module restriction and its real change-of-scalars map. No monoidal or
line-bundle wrapper is needed for the canonical isomorphism itself. -/
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualOpenModuleFrame
universe u
variable {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) (s : Γ(M,U))

def restrictedBasisSection : Γ(M.restrict U.ι, ⊤) :=
  (M.restrictAppIso U.ι ⊤).inv
    (M.presheaf.map (homOfLE (U.ι_image_le ⊤)).op s)

def frameHom :
    (show U.toScheme.Modules from SheafOfModules.unit U.toScheme.ringCatSheaf) ⟶
      M.restrict U.ι :=
  (M.restrict U.ι).unitHomEquivTop.symm (restrictedBasisSection M U s)

private theorem restrictedBasisSection_map (W : U.toScheme.Opens) :
    (M.restrictAppIso U.ι W).hom
      ((M.restrict U.ι).presheaf.map W.leTop.op (restrictedBasisSection M U s)) =
      M.presheaf.map (homOfLE (U.ι_image_le W)).op s := by
  change M.presheaf.map ((U.ι.opensFunctor.map W.leTop).op)
    (M.presheaf.map (homOfLE (U.ι_image_le ⊤)).op s) =
      M.presheaf.map (homOfLE (U.ι_image_le W)).op s
  have hcomp : U.ι.opensFunctor.map W.leTop ≫
      homOfLE (U.ι_image_le (⊤ : U.toScheme.Opens)) =
        homOfLE (U.ι_image_le W) := Subsingleton.elim _ _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hcomp]

/-- On the actual open scheme the section morphism is multiplication by
the same original section, after the canonical ring and module identifications. -/
theorem frameHom_app (W : U.toScheme.Opens) (r : Γ(U.toScheme,W)) :
    (M.restrictAppIso U.ι W).hom
      (Scheme.Modules.Hom.app (X := U.toScheme) (frameHom M U s) W r) =
      (U.ι.appIso W).inv r • M.presheaf.map (homOfLE (U.ι_image_le W)).op s := by
  let R := M.restrict U.ι
  let c : Γ(R,W) := R.presheaf.map W.leTop.op (restrictedBasisSection M U s)
  let b := M.restrictAppIso U.ι W
  let d : Γ(X,U.ι ''ᵁ W) := (U.ι.appIso W).inv r
  have h₁ : Scheme.Modules.Hom.app (X := U.toScheme) (frameHom M U s) W r = r • c :=
    R.unitHomEquivTop_symm_val_app (restrictedBasisSection M U s) W r
  have h₂ : b.hom (r • c) = d • b.hom c := rfl
  exact (congrArg (fun z : Γ(R,W) => b.hom z) h₁).trans
    (h₂.trans (congrArg (d • ·) (restrictedBasisSection_map M U s W)))

/-- A basis on every ambient subopen gives the genuine sheaf isomorphism
on the open subscheme, with the same frame as its hom. -/
def frameIso
    (hs : ∀ (V : X.Opens) (hV : V ≤ U),
      Function.Bijective fun r : Γ(X,V) ↦ r • M.presheaf.map (homOfLE hV).op s) :
    (show U.toScheme.Modules from SheafOfModules.unit U.toScheme.ringCatSheaf) ≅
      M.restrict U.ι := by
  let R := M.restrict U.ι
  let O : U.toScheme.Modules := SheafOfModules.unit U.toScheme.ringCatSheaf
  let f : O ⟶ R := frameHom M U s
  have hIso : IsIso f := by
    refine Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun W => ?_
    rw [ConcreteCategory.isIso_iff_bijective]
    let V := U.ι ''ᵁ W
    let j : Γ(U.toScheme,W) → Γ(X,V) := (U.ι.appIso W).inv
    let k : Γ(R,W) → Γ(M,V) := (M.restrictAppIso U.ι W).hom
    let a : Γ(X,V) → Γ(M,V) := fun r => r • M.presheaf.map (homOfLE (U.ι_image_le W)).op s
    let p : Γ(U.toScheme,W) → Γ(R,W) := fun r => Scheme.Modules.Hom.app (X := U.toScheme) f W r
    have h : k ∘ p = a ∘ j := funext (frameHom_app M U s W)
    have hj : Function.Bijective j := ConcreteCategory.bijective_of_isIso (U.ι.appIso W).inv
    have hk : Function.Bijective k := ConcreteCategory.bijective_of_isIso (M.restrictAppIso U.ι W).hom
    have hc : Function.Bijective (k ∘ p) :=
      (congrArg Function.Bijective h).mpr ((hs V (U.ι_image_le W)).comp hj)
    exact (hk.of_comp_iff' p).mp hc
  exact asIso f

theorem frameIso_hom
    (hs : ∀ (V : X.Opens) (hV : V ≤ U),
      Function.Bijective fun r : Γ(X,V) ↦ r • M.presheaf.map (homOfLE hV).op s) :
    (frameIso M U s hs).hom = frameHom M U s := rfl

end EPI.ActualOpenModuleFrame
