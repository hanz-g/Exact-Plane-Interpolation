import EPIExceptionalTwist
import EPIClosedTestCover
import EPI.SeamRadialChartSmooth

/-! One radial direction per mark detects vanishing on the entire weighted exceptional scheme. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open ProjectiveMarks BlowCenter BlowBase AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Bridge Seam Transverse EPI.Incidence.Coble.Normal Smoothing MarkedSlice
open MonoidalCategory
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R] {b : Ten → R × R} {a : Div}

open ExceptionalWeight RadialChart

theorem vanish_exceptional (d : Separated (coordinates b)) (i : Ten → Fin 2)
    (s : Γ(upstairs (coordinates b) a.1.toNat,⊤)) (h : vanish a d i s) :
    (ExceptionalWeight.weight (coordinates b) (ordersOf a)).subschemeι.pullbackSections
      (upstairs (coordinates b) a.1.toNat) ⊤ s = 0 := by
  apply closed_tests
  intro x
  rcases covering d (chooseAll d) ((ExceptionalWeight.weight (coordinates b)
    (ordersOf a)).subschemeι x) with e|⟨j,k,t⟩
  · exact (misses _ _ (ExceptionalWeight.away d (ordersOf a)) x e).elim
  let L := chooseAll d j
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (thick L k (ordersOf a j))))
  refine ⟨_,_,RadialChart.entry d L k,q,inferInstance,t,?_,?_,?_⟩
  · exact IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.mk_surjective)
  · rw [chart_weight,Scheme.Hom.ker_Spec_map,CommRingCat.hom_ofHom,Ideal.mk_ker]
    exact le_rfl
  · exact (change_charts a d i (fun _ => k) s).mp h j

end
end EPI.Incidence.Coble.Hartogs
