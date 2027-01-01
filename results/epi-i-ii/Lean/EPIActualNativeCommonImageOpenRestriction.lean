import EPIActualNativeIdealSameFractionGluing
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! The same local images on actual ambient opens remain the same
images after restricting precisely to an open subscheme. This uses
the canonical native section comparison, not a new basis. -/
noncomputable section
namespace EPI.ActualNativeCommonImageOpenRestriction
open AlgebraicGeometry CategoryTheory Opposite
open Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

private theorem range_transfer_of_native_square {A B C D : Type u}
    (f : A → B) (g : C → D) (e : A → C) (s : B → D)
    (he : Function.Bijective e) (hs : Function.Injective s)
    (hw : ∀ a, s (f a) = g (e a)) :
    (Function.Injective g → Function.Injective f) ∧
    ∀ b : B, b ∈ Set.range f ↔ s b ∈ Set.range g := by
  refine ⟨?_,?_⟩
  · intro hg x y hxy
    exact he.injective (hg ((hw x).symm.trans ((congrArg s hxy).trans (hw y))))
  · intro b
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨e a,(hw a).symm⟩
    · rintro ⟨c,hc⟩
      obtain ⟨a,ha⟩ := he.surjective c
      exact ⟨a,hs ((hw a).trans ((congrArg g ha).trans hc))⟩

theorem actual_native_restriction_preserves_local_common_image
    {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    {A B M : Y.Modules} (F : A ⟶ M) (G : B ⟶ M) (V : X.Opens)
    (hF : Function.Injective (F.app (j ''ᵁ V)))
    (hG : Function.Injective (G.app (j ''ᵁ V)))
    (hI : Set.range (F.app (j ''ᵁ V)) = Set.range (G.app (j ''ᵁ V))) :
    Function.Injective (((restrictFunctor j).map F).app V) ∧
      Function.Injective (((restrictFunctor j).map G).app V) ∧
      Set.range (((restrictFunctor j).map F).app V) =
        Set.range (((restrictFunctor j).map G).app V) := by
  let eA := (A.restrictAppIso j V).hom
  let eB := (B.restrictAppIso j V).hom
  let eM := (M.restrictAppIso j V).hom
  have hNatF : ((restrictFunctor j).map F).app V ≫ (M.restrictAppIso j V).hom =
      (A.restrictAppIso j V).hom ≫ F.app (j ''ᵁ V) := rfl
  have hNatG : ((restrictFunctor j).map G).app V ≫ (M.restrictAppIso j V).hom =
      (B.restrictAppIso j V).hom ≫ G.app (j ''ᵁ V) := rfl
  have hA := range_transfer_of_native_square (((restrictFunctor j).map F).app V)
    (F.app (j ''ᵁ V)) eA eM (ConcreteCategory.bijective_of_isIso eA)
    (ConcreteCategory.bijective_of_isIso eM).injective
    (ConcreteCategory.congr_hom hNatF)
  have hB := range_transfer_of_native_square (((restrictFunctor j).map G).app V)
    (G.app (j ''ᵁ V)) eB eM (ConcreteCategory.bijective_of_isIso eB)
    (ConcreteCategory.bijective_of_isIso eM).injective
    (ConcreteCategory.congr_hom hNatG)
  refine ⟨hA.1 hF,hB.1 hG,?_⟩
  ext z
  exact (hA.2 z).trans ((Iff.of_eq (congrArg (fun s : Set Γ(M,(j ''ᵁ V)) => eM z ∈ s) hI)).trans
    (hB.2 z).symm)

end EPI.ActualNativeCommonImageOpenRestriction
