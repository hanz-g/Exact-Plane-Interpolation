import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

namespace BiranII.SecondPhysicalVerticalMarkedRange
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem physical_vertical_marked_range_is_precise_inherited_open
    {X F Ev B : Scheme.{u}} (V : X.affineOpens)
    (f : F ⟶ X) (v : Ev ⟶ F) (e : Ev ⟶ X) [IsClosedImmersion e]
    (q : B ⟶ Spec Γ(X,V.val)) (j : B ⟶ F) (jV : B ⟶ Ev)
    (_hv : v ≫ f = e) (_hj : jV ≫ v = j)
    (_H : IsPullback j q f (show IsAffineOpen V.val from V.property).fromSpec) :
    Set.range jV = (e ⁻¹ᵁ V.val : Set ↥Ev) := by
  let hA : IsAffineOpen V.val := V.property
  let inc := hA.fromSpec
  have hInj : Function.Injective v := by
    intro x y hxy
    apply e.isClosedEmbedding.injective
    have hEval (p : ↥Ev) : e p = f (v p) :=
      (congrArg (fun (m : Ev ⟶ X) => m p) _hv.symm).trans (Scheme.Hom.comp_apply v f p)
    exact (hEval x).trans ((congrArg f hxy).trans (hEval y).symm)
  have hEval (p : ↥B) : v (jV p) = j p :=
    (Scheme.Hom.comp_apply jV v p).symm.trans
      (congrArg (fun (m : B ⟶ F) => m p) _hj)
  have hSq (p : ↥B) : f (j p) = inc (q p) :=
    (Scheme.Hom.comp_apply j f p).symm.trans
      ((congrArg (fun (m : B ⟶ X) => m p) _H.w).trans (Scheme.Hom.comp_apply q inc p))
  have hE (p : ↥Ev) : f (v p) = e p :=
    (Scheme.Hom.comp_apply v f p).symm.trans
      (congrArg (fun (m : Ev ⟶ X) => m p) _hv)
  have hR : Set.range inc = (V.val : Set ↥X) := hA.range_fromSpec
  ext x
  change x ∈ Set.range jV ↔ e x ∈ V.val
  constructor
  · rintro ⟨y,rfl⟩
    have hx : e (jV y) ∈ Set.range inc :=
      ⟨q y, ((hE (jV y)).symm.trans ((congrArg f (hEval y)).trans (hSq y))).symm⟩
    exact (congrArg (fun T : Set ↥X => e (jV y) ∈ T) hR).mp hx
  · intro hx
    have hr : e x ∈ Set.range inc := (congrArg (fun T : Set ↥X => e x ∈ T) hR).mpr hx
    obtain ⟨y,hy⟩ := hr
    have hxy : f.base (v x) = inc.base y := (hE x).trans hy.symm
    obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback _H (v x) y hxy
    exact ⟨z,hInj ((hEval z).trans hz)⟩

end
end BiranII.SecondPhysicalVerticalMarkedRange
