import EPIStrictLineChange
import EPIPulledEquation
import EPIReadStrictPolynomial

/-! Specialization of the recovered polynomial, with no flatness hypothesis. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open ProjectiveMarks BlowCenter BlowBase AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Bridge Seam Transverse EPI.Incidence.Coble.Normal Smoothing MarkedSlice
open MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
attribute [local instance] Hartogs.over
variable {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
variable {b : Ten → R × R} {v : Ten → S × S}

theorem change_read (d : Separated (coordinates b)) (e : Separated (coordinates v))
    (g : Surface (coordinates v) ⟶ Surface (coordinates b))
    (p : down (coordinates v) ≫ planeMap σ = g ≫ down (coordinates b))
    (q : PlaneBase.change σ (coordinates b) = coordinates v) (a : Div) :
    ∃ k : strict v a ≅ (pullback g).obj (strict b a), ∀ r : Γ(strict b a,⊤),
      (polynomial e a (k.inv.app ⊤ (pullTop g (strict b a) r))).val =
        MvPolynomial.map σ (polynomial d a r).val := by
  obtain ⟨k,h⟩ := strict_change σ d e g p q a
  refine ⟨k,fun r => ?_⟩
  obtain ⟨F,hF⟩ := (homogeneousChartEquiv R a.1.toNat).surjective (polynomial d a r)
  have u := (polynomial_eq d a r F).mp hF.symm
  have l := compare_sections g (forget v a) (forget b a) k (raisedIso σ g p _) h r
  rw [u,mapped_raised] at l
  rw [(polynomial_eq e a _ (mapped σ F)).mpr l,← hF]
  exact mapped_value σ F

end
end EPI.Incidence.Coble.Hartogs
