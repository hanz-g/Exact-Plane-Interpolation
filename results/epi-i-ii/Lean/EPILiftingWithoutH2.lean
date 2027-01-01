import EPIEmbeddedSplitting
import EPIEmbeddedGeneralCriterion

/-! The actual embedded criterion needs only H¹(O_Y) = 0.
There is no H² assumption, even on the central fibre. -/
namespace EPI.ActualNormalConnecting.Realized
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ExtRow EPI.ExtRow.Thickening LineExtension
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}}
  [Y.Over (Spec (CommRingCat.of k))] (i : Y ⟶ X) {ε : Γ(X, ⊤)}
  (T : Thickening ε (central i)) (M : InvertibleSheaf X)
  (C : Realized k ((pullback i).obj M.obj))
  [IsClosedImmersion i] [IsIntegral Y]

theorem obstruction_modulo (hp : T.p = quotient i) (n : ℕ)
    (x : Cohomology (M.obj ⊗ central i) n) :
    cohomologyMap (coefficientIso i T M C).hom n
        ((inside i M C).cohomologyPullback (M.obj ⊗ central i) n x) = 0 ↔
      ∃ u : Cohomology (central i) n, cohomologyMap (imageArrow i M C) n u = x := by
  obtain ⟨w,h⟩ := C.equation
  obtain ⟨q,hq,z,s⟩ := central_equation i C.ideal.subschemeι T hp M (sectionArrow i M C) w h
  exact effect_kernel (inside i M C) (T.overLine M) (imageArrow i M C)
    (conormalBundle C.cartier) (coefficientIso i T M C) (T.parameter_line M)
    (parameter_zero i T M C) q hq z s n x

theorem obstruction_zero_of_h1 (hp : T.p = quotient i)
    (h1 : Subsingleton (Cohomology (line Y) 1)) :
    restrictedObstruction i T M C = 0 ↔ Lifts i M C := by
  have h : Subsingleton (Cohomology (central i) 1) :=
    (direct_bijective i (line Y) 1).injective.subsingleton
  refine (obstruction_modulo i T M C hp 1 (obstructionOnTotal i T M C)).trans ?_
  rw [← obstruction_vanish i T M C hp]
  constructor
  · rintro ⟨u,hu⟩
    exact hu.symm.trans ((congrArg (cohomologyMap (imageArrow i M C) 1)
      (h.elim u 0)).trans (map_zero _))
  · exact fun hx => ⟨0, (map_zero _).trans hx.symm⟩

end
end EPI.ActualNormalConnecting.Realized
