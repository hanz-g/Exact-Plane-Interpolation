import EPIPaperICommonGermDiagonalTest

/-! The zeroth and second cohomology dimensions on the full Picard group. -/
namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]


def betti (A : LineBundleClass X) (q : ℕ) :=
  LineBundleClass.lift (fun L => Module.finrank K (Cohomology L.obj q))
    (fun _ _ h => finrank_cohomology_congr K h.some q) A

theorem betti_mk (L : InvertibleSheaf X) (q : ℕ) :
    betti K (mk L) q = Module.finrank K (Cohomology L.obj q) :=
  LineBundleClass.lift_mk L

theorem betti_zero (L : InvertibleSheaf X) :
    betti K (mk L) 0 = Module.finrank K Γ(L.obj,⊤) := by
  rw [betti_mk,finrank_cohomology_zero_eq_finrank_globalSections]

abbrev euler (A : LineBundleClass X) := LineBundleClass.eulerCharBelow K A 3

theorem surface_euler (A : LineBundleClass X) :
    euler K A = (betti K A 0 : ℤ) - betti K A 1 + betti K A 2 := by
  obtain ⟨L,rfl⟩ := mk_surjective A
  rw [euler,LineBundleClass.eulerCharBelow_mk,show 3 = 2+1 by rfl,
    eulerCharBelow_succ,eulerCharBelow_two,betti_mk,betti_mk,betti_mk]
  norm_num

theorem upper_of_empty {A : LineBundleClass X} (h : betti K A 0 = 0) :
    euler K A ≤ betti K A 2 := by
  rw [surface_euler,h]
  omega

end
end EPI.Incidence.Coble.GeometricNef
