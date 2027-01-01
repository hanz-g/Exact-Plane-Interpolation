import EPIPaperIActualNativeConormalDegreeSixPolynomial
import EPIPaperIActualNativeConormalDegreeThreeChartCoordinates

/-! The same native degree-three projective arrow: actual six-term section relation gives the
literal affine chart equation under the actual projective chart coordinate pullbacks. -/
namespace EPI.NativeConormalRatio
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open scoped AlgebraicGeometry Matrix
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable {D : Scheme.{u}}
variable {R : Type u} [CommRing R]

open EPI.Incidence.Coble.ActualSecondGeometry
theorem actual_native_conormal_degree_three_cubic_equation
    (M : InvertibleSheaf D) (z : Γ(M.obj,⊤))
    (x : Γ((M.objTensorPow 2).obj,⊤)) (y : Γ((M.objTensorPow 3).obj,⊤))
    (c : R →+* Γ(D,⊤)) (d : Fin 6 → R)
    (hCover : (⨆ i : ULift.{u,0} (Fin 3),
        (M.objTensorPow 3).obj.nonvanishingLocus
          ((![tensorPowSection z 3,tmulRight M.obj x z,y] : Fin 3 → Γ((M.objTensorPow 3).obj,⊤)) i.down)) = ⊤)
    (hRel :
      let x₂₂ := native_conormal_power_product M 2 2 x x
      let x₂₃ := native_conormal_power_product M 2 3 x y
      let x₂₂₂ := native_conormal_power_product M 4 2 x₂₂ x
      let b₃ := c (d 0) • tensorPowSection z 3 + c (d 1) • tmulRight M.obj x z + c (d 2) • y
      let b₄ := tmulRight M.obj b₃ z + c (d 3) • x₂₂
      let b₅ := tmulRight M.obj b₄ z + c (d 4) • x₂₃
      let b₆ := tmulRight M.obj b₅ z + c (d 5) • x₂₂₂
      b₆ = native_conormal_power_product M 3 3 y y) :

    let U := M.obj.nonvanishingLocus z
    let P := M.objTensorPow 3
    let s : ULift.{u,0} (Fin 3) → Γ(P.obj,⊤) :=
      fun i => (![tensorPowSection z 3,tmulRight M.obj x z,y] : Fin 3 → Γ(P.obj,⊤)) i.down
    let G : ℕ → Submodule R (MvPolynomial (ULift.{u,0} (Fin 3)) R) :=
      MvPolynomial.homogeneousSubmodule (ULift.{u,0} (Fin 3)) R
    let φ : D ⟶ Proj G := P.projectiveMap (I := ULift.{u,0} (Fin 3)) (R := R) s c hCover
    let i₀ : ULift.{u,0} (Fin 3) := ULift.up (0 : Fin 3)
    let i₁ : ULift.{u,0} (Fin 3) := ULift.up (1 : Fin 3)
    let i₂ : ULift.{u,0} (Fin 3) := ULift.up (2 : Fin 3)
    let B := Proj.basicOpen G (MvPolynomial.X (R := R) i₀)
    ∃ hU : U ≤ φ ⁻¹ᵁ B,
      φ ⁻¹ᵁ B = U ∧
      let Xc := φ.appLE B U hU (Proj.awayToSection G (MvPolynomial.X (R := R) i₀)
        (TauCeti.MvPolynomial.awayXRatio i₀ i₁))
      let Yc := φ.appLE B U hU (Proj.awayToSection G (MvPolynomial.X (R := R) i₀)
        (TauCeti.MvPolynomial.awayXRatio i₀ i₂))
      let C := fun k : Fin 6 => D.presheaf.map U.leTop.op (c (d k))
      Yc^2 = C 0 + C 1 * Xc + C 2 * Yc + C 3 * Xc^2 + C 4 * (Xc*Yc) + C 5 * Xc^3 := by
  intro U P s G φ i₀ i₁ i₂ B
  have hPoly := actual_native_conormal_degree_six_polynomial_readback M z x y
    (fun i : Fin 6 => c (d i)) hRel
  obtain ⟨hU,hOpen,hX,hY⟩ :=
    actual_native_conormal_degree_three_chart_coordinates M z x y c hCover
  refine ⟨hU,hOpen,?_⟩
  rw [hX,hY]
  exact hPoly

end
end EPI.NativeConormalRatio
