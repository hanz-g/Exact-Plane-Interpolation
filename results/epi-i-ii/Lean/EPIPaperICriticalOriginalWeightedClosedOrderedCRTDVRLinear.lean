import EPIPaperICriticalOriginalProperRelativeWeightedClosedFrameDVRLinear
import EPIPaperICriticalOriginalWeightedClosedOrderedCoefficientDVRScalar
import EPIPaperICriticalOriginalRelativeClosedWeightedStructuralGamma

/-! The exact structural Γ/ordered CRT comparison, now linear over the
original DVR with the scalar induced by the genuine closed immersion. -/
namespace EPIPaperI.CriticalOriginalWeightedClosedOrderedCRTDVRLinear
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
open EPIPaperI.CriticalOriginalProperRelativeClosedOrderedFatPointCRT
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedFrameDVRLinear
open EPIPaperI.CriticalOriginalProjectiveNativeHomogeneousPullbackScalar
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra
open EPIPaperI.CriticalOriginalWeightedClosedOrderedCoefficientDVRScalar
open EPIPaperI.CriticalOriginalRelativeClosedWeightedStructuralGamma

def actualNativeOrderedClosedCRTDVRLinearEquiv (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    let Z := (actualWeightedOnProperRelative p hp n).subscheme
    letI : Module (Base k) Γ(Z, ⊤) := Module.compHom Γ(Z, ⊤) (actualNativeClosedWeightedTopCoefficient p hp n)
    (∀ j : Fin 10, Plane k ⧸ sameOrderedFatPointFactor p n j) ≃ₗ[Base k] Γ(Z, ⊤) := by
  let Z := (actualWeightedOnProperRelative p hp n).subscheme
  let T := ∀ j : Fin 10, Plane k ⧸ sameOrderedFatPointFactor p n j
  let θ := actualNativeClosedWeightedTopCoefficient p hp n
  letI : Module (Base k) Γ(Z, ⊤) := Module.compHom Γ(Z, ⊤) θ
  change T ≃ₗ[Base k] Γ(Z, ⊤)
  let e := actualClosedWeightedOrderedJetCoefficient p hp n
  exact
    { toEquiv := Equiv.ofBijective e (actual_closed_weighted_ordered_jet_coefficient_bijective p hp n)
      map_add' := map_add e
      map_smul' := fun c x => by
        let a : T := fun j => algebraMap (Base k) (Plane k ⧸ sameOrderedFatPointFactor p n j) c
        have hx : c • x = a * x := funext fun j => Algebra.smul_def c (x j)
        let i := (actualWeightedOnProperRelative p hp n).subschemeι
        let κ := originalNativeProjectiveTopCoefficient (originalRelativeTwoOpenProjection p hp)
        have hi : i.appLE ⊤ ⊤ (Scheme.Hom.preimage_top i).ge = i.appTop := i.appLE_eq_app
        have ha : e a = θ c :=
          (actual_closed_weighted_ordered_coefficient_DVR_scalar p hp n c).trans
            (congrArg (fun φ : Γ(originalRelativeTwoOpenGlued p hp, ⊤) ⟶ Γ(Z, ⊤) =>
              φ.hom (κ c)) hi.symm)
        change e (c • x) = θ c * e x
        exact (congrArg e hx).trans ((map_mul e a x).trans (congrArg (fun y => y * e x) ha)) }

theorem actualNativeOrderedClosedCRTDVRLinearEquiv_apply (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ)
    (x : ∀ j : Fin 10, Plane k ⧸ sameOrderedFatPointFactor p n j) :
    actualNativeOrderedClosedCRTDVRLinearEquiv p hp n x =
      actualClosedWeightedOrderedJetCoefficient p hp n x := rfl

end
end EPIPaperI.CriticalOriginalWeightedClosedOrderedCRTDVRLinear
