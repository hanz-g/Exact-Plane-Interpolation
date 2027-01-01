import EPIExtensionRow
import EPIThickeningTensor
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-! Local sections of a fixed-endpoint pullback extension record the two components, including the sign of a changed lift. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {A B Q : X.Modules} (D : ExtRow A Q) (b : B ⟶ Q) {U : X.Opens}

abbrev first := Limits.pullback.fst D.p b

theorem components (x : Γ(D.E,U)) (y : Γ(B,U))
    (h : D.p.app U x = b.app U y) :
    ∃ s : Γ((D.along b).E,U), (first D b).app U s = x ∧ (D.along b).p.app U s = y := by
  have P := (IsPullback.of_hasPullback D.p b).map
    ((sectionsFunctor U) ⋙ forget (ModuleCat Γ(X,U)))
  exact Limits.Types.exists_of_isPullback P x y h

theorem ext {s t : Γ((D.along b).E,U)} (h : (first D b).app U s = (first D b).app U t)
    (k : (D.along b).p.app U s = (D.along b).p.app U t) : s = t := by
  have P := (IsPullback.of_hasPullback D.p b).map
    ((sectionsFunctor U) ⋙ forget (ModuleCat Γ(X,U)))
  exact Limits.Types.ext_of_isPullback P (x₁ := s) (y₁ := t) h k

theorem first_i (z : Γ(A,U)) :
    (first D b).app U ((D.along b).i.app U z) = D.i.app U z :=
  congrArg (fun f => (f : A ⟶ D.E).app U z) (D.into_fst b)

theorem last_i (z : Γ(A,U)) :
    (D.along b).p.app U ((D.along b).i.app U z) = 0 :=
  congrArg (fun f => (f : A ⟶ B).app U z) (D.into_snd b)

theorem change {s t : Γ((D.along b).E,U)} (z : Γ(A,U))
    (h : (first D b).app U s = (first D b).app U t + D.i.app U z)
    (k : (D.along b).p.app U s = (D.along b).p.app U t) :
    s = t + (D.along b).i.app U z := by
  apply ext D b
  · exact h.trans ((congrArg ((first D b).app U t + ·) (first_i D b z).symm).trans
      (_root_.map_add ((first D b).app U).hom t ((D.along b).i.app U z)).symm)
  · exact k.trans ((add_zero _).symm.trans ((congrArg ((D.along b).p.app U t + ·)
      (last_i D b z).symm).trans
      (_root_.map_add ((D.along b).p.app U).hom t ((D.along b).i.app U z)).symm))

end
end EPI.Incidence.Coble.TwoWeights.Lift
