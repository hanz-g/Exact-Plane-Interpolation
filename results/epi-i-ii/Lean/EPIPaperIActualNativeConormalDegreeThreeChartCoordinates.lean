import EPIPaperIActualNativeConormalPowerRatio

/-! Actual projective coordinate pullbacks on the original z-chart and the literal three
degree-three sections. In particular the two coordinate ratios are the previously defined
native degree-two and degree-three coefficients, not arbitrary rational functions. -/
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

theorem actual_native_conormal_degree_three_chart_coordinates
    (M : InvertibleSheaf D) (z : Γ(M.obj,⊤))
    (x : Γ((M.objTensorPow 2).obj,⊤)) (y : Γ((M.objTensorPow 3).obj,⊤))
    (c : R →+* Γ(D,⊤))
    (hCover : (⨆ i : ULift.{u,0} (Fin 3),
        (M.objTensorPow 3).obj.nonvanishingLocus
          ((![tensorPowSection z 3,tmulRight M.obj x z,y] : Fin 3 → Γ((M.objTensorPow 3).obj,⊤)) i.down)) = ⊤) :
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
      φ.appLE B U hU (Proj.awayToSection G (MvPolynomial.X (R := R) i₀)
        (TauCeti.MvPolynomial.awayXRatio i₀ i₁)) =
          native_conormal_power_ratio M z 2 (by decide) x ∧
      φ.appLE B U hU (Proj.awayToSection G (MvPolynomial.X (R := R) i₀)
        (TauCeti.MvPolynomial.awayXRatio i₀ i₂)) =
          native_conormal_power_ratio M z 3 (by decide) y := by
  intro U P s G φ i₀ i₁ i₂ B
  let V := P.obj.nonvanishingLocus (s i₀)
  have hV : V = U := by
    change (TauCeti.tensorPow M.obj 3).nonvanishingLocus (tensorPowSection z 3) =
      M.obj.nonvanishingLocus z
    exact Scheme.Modules.nonvanishingLocus_tensorPowSection z (by decide : 0 < (3 : ℕ))
  have hp : φ ⁻¹ᵁ B = V :=
    P.projectiveMap_preimage_basicOpen (I := ULift.{u,0} (Fin 3)) (R := R) s c hCover i₀
  let hUV : U ≤ V := hV.ge
  let hU : U ≤ φ ⁻¹ᵁ B := hUV.trans hp.ge
  refine ⟨hU,hp.trans hV,?_⟩
  have hAll (i : ULift.{u,0} (Fin 3)) :
      φ.appLE B U hU (Proj.awayToSection G (MvPolynomial.X (R := R) i₀)
        (TauCeti.MvPolynomial.awayXRatio i₀ i)) =
          native_conormal_power_ratio M z 3 (by decide) (s i) := by
    let q := Proj.awayToSection G (MvPolynomial.X (R := R) i₀)
      (TauCeti.MvPolynomial.awayXRatio i₀ i)
    have hLocal : φ.appLE B V hp.ge q = P.sectionRatio s i₀ i :=
      P.projectiveMap_appLE_awayXRatio (I := ULift.{u,0} (Fin 3)) (R := R) s c hCover i₀ i
    have hRes :
        D.presheaf.map (homOfLE hUV).op (φ.appLE B V hp.ge q) =
          φ.appLE B U hU q :=
      ConcreteCategory.congr_hom (φ.appLE_map hp.ge (homOfLE hUV).op) q
    have hCoeff :=
      (P.eq_map_sectionRatio_iff s i₀ i hUV
        (native_conormal_power_ratio M z 3 (by decide) (s i))).2 (by
          change _ • P.obj.presheaf.map U.leTop.op (tensorPowSection z 3) =
            P.obj.presheaf.map U.leTop.op (s i)
          rw [Scheme.Modules.map_tensorPowSection U.leTop z 3]
          exact actual_native_conormal_power_ratio_spec M z 3 (by decide) (s i))
    exact hRes.symm.trans
      ((congrArg (fun r : Γ(D,V) => D.presheaf.map (homOfLE hUV).op r) hLocal).trans hCoeff.symm)
  constructor
  · exact (hAll i₁).trans (actual_native_conormal_power_ratio_prepend M z 2 (by decide) x)
  · exact hAll i₂

end
end EPI.NativeConormalRatio
