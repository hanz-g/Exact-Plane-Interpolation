import EPIPaperICommonLiftCoordinatesOnCurve

/-! Reducing the moving chart gives the fixed blow-up map, and any reading killing the base parameter factors on coefficients. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter Hartogs BinaryFrame Bridge
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Proj.twistingSheaf
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R] {d : ℕ}


open Copies (SpecOf)
open EPIPaperI.CriticalActualRelativeReesSecondProjectiveFrame
open RadialChart (radius restrictRing RingOf)

open BlowBase EPI.ActualNormalConnecting
open Seam Transverse EPI.Incidence.Coble.Normal Smoothing MarkedSlice
open EPI.PolynomialJet
attribute [local instance] Hartogs.over
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)
  {b : Ten → R × R} (σ : R →+* K) (τ : K →+* R) (u : σ.comp τ = RingHom.id K)


open PlaneBlowup MvPolynomial
theorem chart_reduction (z : R × R) (m : Fin 2) (p : Bin R) :
    MvPolynomial.map σ (moving z m p) =
      blow (σ z.1,σ z.2) m (MvPolynomial.map σ p) := by
  have r : (MvPolynomial.map σ).comp (moving z m) =
      (blow (σ z.1,σ z.2) m).comp (MvPolynomial.map σ) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply,moving_C,map_C,blow_C]
    intro l
    simp only [RingHom.comp_apply,moving_X,map_add,map_mul,map_X,map_C,coords_map,blow_X]
    by_cases h : l = m <;> simp [PlaneBlowup.ray,h]
  exact DFunLike.congr_fun r p

variable {S : Type u} [CommRing S] (e : R) (χ : Bin R →+* S)
  (red : ∀ r, ∃ y, r = τ (σ r) + e*y)

include red in
theorem from_reduction (z : χ (MvPolynomial.C e) = 0) (p : Bin R) :
    χ p = χ (MvPolynomial.map τ (MvPolynomial.map σ p)) := by
  have r : χ = (χ.comp (MvPolynomial.map τ)).comp (MvPolynomial.map σ) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      obtain ⟨y,h⟩ := red x
      simp only [RingHom.comp_apply,map_C]
      exact (congrArg (fun b => χ (MvPolynomial.C b)) h).trans
        (by rw [map_add,map_mul,map_add,map_mul,z,zero_mul,add_zero])
    intro k
    simp only [RingHom.comp_apply,map_X]
  exact DFunLike.congr_fun r p

end
end EPI.Incidence.Coble.TwoWeights.Lift
