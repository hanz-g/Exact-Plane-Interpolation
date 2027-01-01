import EPIExtensionClassification
import EPIActualNormalBundle

/-! Apply the class calculation to the actual conormal on an effective
Cartier divisor. Tensor on the right by its dual and evaluate at 1. -/
namespace EPI.ActualNormalConnecting
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

namespace LineExtension
variable {Y : Scheme.{u}} (L : InvertibleSheaf Y)

abbrev Rows := ExtRow (unitLine Y) L.obj

abbrev trivialization : unitLine Y ≅ L.tensorRightDualEquivalence.functor.obj L.obj :=
  L.evaluationDualIso.symm

def unitor : L.tensorRightDualEquivalence.functor.obj (unitLine Y) ≅ L.obj.dual :=
  (λ_ L.dual.obj) ≪≫ eqToIso (InvertibleSheaf.dual_obj L)

def value (R : Rows L) : Cohomology L.obj.dual 1 :=
  cohomologyAddEquivOfIso (unitor L) 1 (R.boundary (F := L.tensorRightDualEquivalence)
    (trivialization L))

theorem onto : Function.Surjective (value L) :=
  (cohomologyAddEquivOfIso (unitor L) 1).surjective.comp
    (ExtRow.onto (F := L.tensorRightDualEquivalence) (B := L.obj)
      (trivialization L) (unitLine Y))

theorem same_iff (R S : Rows L) :
    R.Same S ↔ value L R = value L S :=
  (ExtRow.same_iff (F := L.tensorRightDualEquivalence) (trivialization L) R S).trans
    (cohomologyAddEquivOfIso (unitor L) 1).injective.eq_iff.symm

theorem zero_iff (R : Rows L) :
    value L R = 0 ↔ ∃ r : L.obj ⟶ R.E, r ≫ R.p = 𝟙 L.obj := by
  let e := cohomologyAddEquivOfIso (unitor L) 1
  exact (show e _ = 0 ↔ _ from (map_eq_zero_iff e e.injective)).trans
    (R.boundary_zero_iff (F := L.tensorRightDualEquivalence) (trivialization L))
end LineExtension

variable {X : Scheme.{u}} {I : X.IdealSheafData}

abbrev conormalRows (I : X.IdealSheafData) :=
  ExtRow (unitLine I.subscheme) (conormal I)

def conormalBundle (h : I.IsEffectiveCartier) : InvertibleSheaf I.subscheme :=
  (InvertibleSheaf.pullback I.subschemeι).obj h.toInvertibleSheaf

def extensionClass (h : I.IsEffectiveCartier) (R : conormalRows I) : Cohomology (normal I) 1 :=
  LineExtension.value (conormalBundle h) R

theorem classify_conormal (h : I.IsEffectiveCartier) :
    Function.Surjective (extensionClass h) ∧
    (∀ R S : conormalRows I, R.Same S ↔ extensionClass h R = extensionClass h S) ∧
    (∀ R : conormalRows I, extensionClass h R = 0 ↔
      ∃ r : conormal I ⟶ R.E, r ≫ R.p = 𝟙 (conormal I)) :=
  ⟨LineExtension.onto (conormalBundle h),LineExtension.same_iff (conormalBundle h),
    LineExtension.zero_iff (conormalBundle h)⟩

end
end EPI.ActualNormalConnecting
