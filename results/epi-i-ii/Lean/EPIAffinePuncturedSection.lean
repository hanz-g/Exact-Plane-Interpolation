import EPIPuncturedDescent
import Mathlib.AlgebraicGeometry.AffineScheme

/-! Extension across a puncture inside an affine open. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {X : Scheme.{u}} {U V W : X.Opens}

abbrev restr (i : V ≤ U) : Γ(X,U) →+* Γ(X,V) :=
  (X.presheaf.map (homOfLE i).op).hom

theorem chain (i : V ≤ U) (j : W ≤ V) (a : Γ(X,U)) :
    restr j (restr i a) = restr (j.trans i) a := by
  change (X.presheaf.map (homOfLE i).op ≫ X.presheaf.map (homOfLE j).op) a = _
  rw [← Functor.map_comp]
  rfl

variable {x y : Γ(X,U)}

theorem pair (hU : IsAffineOpen U) (hx : IsLeftRegular x)
    (hy : IsLeftRegular y) (h : Saturated x y)
    (i : X.basicOpen x ≤ V) (j : X.basicOpen y ≤ V) (s : Γ(X,V)) :
    ∃! r : Γ(X,U), restr (X.basicOpen_le x) r = restr i s ∧
      restr (X.basicOpen_le y) r = restr j s := by
  have d : X.basicOpen (x*y) ≤ X.basicOpen x := by rw [X.basicOpen_mul]; exact inf_le_left
  have e : X.basicOpen (x*y) ≤ X.basicOpen y := by rw [X.basicOpen_mul]; exact inf_le_right
  let _ := hU.isLocalization_basicOpen x
  let _ := hU.isLocalization_basicOpen y
  let _ := hU.isLocalization_basicOpen (x*y)
  exact descend hx hy h (restr d) (restr e)
    (chain (X.basicOpen_le x) d) (chain (X.basicOpen_le y) e)
    ((chain i d s).trans (chain j e s).symm)

end
end EPI.Incidence.Coble.Hartogs
