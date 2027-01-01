import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! An actual map of sheaves of modules factors through an injective
actual module morphism once its values lift on every open. The local
lifts are forced to be linear and commute with restriction. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualModulePointwiseLift
universe u
variable {X : Scheme.{u}} {A B C : X.Modules}

private def linearLiftOn (f : A ⟶ C) (m : B ⟶ C) (U : X.Opens)
    (hinj : Function.Injective (m.app U))
    (h : ∀ s : Γ(A,U), ∃ t : Γ(B,U), m.app U t = f.app U s) :
    Γ(A,U) →ₗ[Γ(X,U)] Γ(B,U) where
  toFun s := Classical.choose (h s)
  map_add' s t := by
    apply hinj
    rw [map_add (m.app U).hom, Classical.choose_spec (h (s+t)),
      Classical.choose_spec (h s), Classical.choose_spec (h t)]
    exact map_add (f.app U).hom s t
  map_smul' r s := by
    apply hinj
    change m.app U (Classical.choose (h (r • s))) =
      m.app U (r • Classical.choose (h s))
    let z : Γ(B,U) := Classical.choose (h s)
    let w : Γ(B,U) := Classical.choose (h (r • s))
    have hw : m.app U w = f.app U (r • s) := Classical.choose_spec (h (r • s))
    have hz : m.app U z = f.app U s := Classical.choose_spec (h s)
    exact hw.trans ((Scheme.Modules.Hom.app_smul f r s).trans
      ((congrArg (fun z' : Γ(C,U) => r • z') hz.symm).trans
        (Scheme.Modules.Hom.app_smul m r z).symm))

private theorem linearLiftOn_read (f : A ⟶ C) (m : B ⟶ C) (U : X.Opens)
    (hinj : Function.Injective (m.app U))
    (h : ∀ s : Γ(A,U), ∃ t : Γ(B,U), m.app U t = f.app U s)
    (s : Γ(A,U)) : m.app U (linearLiftOn f m U hinj h s) = f.app U s :=
  Classical.choose_spec (h s)

private def uniqueLift (f : A ⟶ C) (m : B ⟶ C)
    (hinj : ∀ U : X.Opens, Function.Injective (m.app U))
    (h : ∀ (U : X.Opens) (s : Γ(A,U)), ∃ t : Γ(B,U), m.app U t = f.app U s) : A ⟶ B where
  val.app U := by
    letI : CommRing (X.ringCatSheaf.obj.obj U) :=
      inferInstanceAs (CommRing (X.presheaf.obj U))
    exact ModuleCat.ofHom (linearLiftOn f m U.unop (hinj U.unop) (h U.unop))
  val.naturality {U V} g := by
    ext s
    let q (W : X.Opens) := linearLiftOn f m W (hinj W) (h W)
    change q V.unop (A.val.map g s) = B.val.map g (q U.unop s)
    apply hinj V.unop
    have h₁ : m.app V.unop (q V.unop (A.val.map g s)) =
        f.app V.unop (A.val.map g s) :=
      linearLiftOn_read f m V.unop (hinj V.unop) (h V.unop) _
    have h₂ : f.app V.unop (A.val.map g s) = C.val.map g (f.app U.unop s) :=
      PresheafOfModules.naturality_apply f.val g s
    have h₃ : C.val.map g (f.app U.unop s) =
        C.val.map g (m.app U.unop (q U.unop s)) :=
      congrArg (fun w : Γ(C,U.unop) => C.val.map g w)
        (linearLiftOn_read f m U.unop (hinj U.unop) (h U.unop) s).symm
    have h₄ : m.app V.unop (B.val.map g (q U.unop s)) =
        C.val.map g (m.app U.unop (q U.unop s)) :=
      PresheafOfModules.naturality_apply m.val g (q U.unop s)
    exact h₁.trans (h₂.trans (h₃.trans h₄.symm))

/-- Explicit native factorization with an equality of actual morphisms. -/
theorem exists_native_factor_of_every_open (f : A ⟶ C) (m : B ⟶ C)
    (hinj : ∀ U : X.Opens, Function.Injective (m.app U))
    (h : ∀ (U : X.Opens) (s : Γ(A,U)), ∃ t : Γ(B,U), m.app U t = f.app U s) :
    ∃ d : A ⟶ B, d ≫ m = f := by
  refine ⟨uniqueLift f m hinj h, Scheme.Modules.hom_ext _ _ fun U => ?_⟩
  ext s
  exact linearLiftOn_read f m U (hinj U) (h U) s

end EPI.ActualModulePointwiseLift
