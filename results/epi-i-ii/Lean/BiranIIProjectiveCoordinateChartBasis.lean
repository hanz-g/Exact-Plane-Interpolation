import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-! The target polynomial projective chart has exactly the labelled
normalized coordinates X_j/X_i. This is a target identification,
not a substitution of an abstract model for the original exceptional fibre. -/
namespace BiranII.ProjectiveCoordinateChartBasis
open HomogeneousLocalization
open MvPolynomial
set_option autoImplicit false
noncomputable section
universe u v

variable {σ : Type v} {k : Type u} [CommRing k] (i : σ)
attribute [local instance] MvPolynomial.gradedAlgebra

local notation "P" => (MvPolynomial σ k)
local notation "D" => (MvPolynomial {j : σ // j ≠ i} k)
local notation "H" => (Away (MvPolynomial.homogeneousSubmodule σ k) (MvPolynomial.X i))


private def coordinateChartBasisHom : D →ₐ[k] H :=
  (MvPolynomial.aeval (TauCeti.MvPolynomial.awayXRatio (R := k) i)).comp
    (MvPolynomial.rename Subtype.val)

private theorem coordinateChartBasisHom_X (j : {j : σ // j ≠ i}) :
    coordinateChartBasisHom (k := k) i (MvPolynomial.X j) =
      TauCeti.MvPolynomial.awayXRatio i j.val := by
  change MvPolynomial.aeval _ (MvPolynomial.rename Subtype.val (MvPolynomial.X j)) = _
  rw [MvPolynomial.rename_X, MvPolynomial.aeval_X]

def projectiveCoordinateChartBasis : D ≃ₐ[k] H := by
  classical
  let u : P →+* D := MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j => if hj : j = i then 1 else MvPolynomial.X ⟨j, hj⟩)
  have hi : u (MvPolynomial.X i) = 1 := by simp [u]
  let ψ : H →+* D :=
    Away.lift (MvPolynomial.homogeneousSubmodule σ k) u (hi ▸ isUnit_one)
  have hcomp :
      ψ.comp (MvPolynomial.aeval (TauCeti.MvPolynomial.awayXRatio (R := k) i)).toRingHom = u :=
    RingHom.lift_comp_aeval_awayXRatio u i hi
  let g : D →ₐ[k] H := coordinateChartBasisHom i
  have hleft : ψ.comp g.toRingHom = RingHom.id D := by
    change (ψ.comp (MvPolynomial.aeval
      (TauCeti.MvPolynomial.awayXRatio (R := k) i)).toRingHom).comp
      (MvPolynomial.rename Subtype.val).toRingHom = RingHom.id D
    rw [hcomp]
    apply MvPolynomial.ringHom_ext
    · intro b
      change u (MvPolynomial.rename Subtype.val (MvPolynomial.C b)) = MvPolynomial.C b
      simp [u]
    · intro j
      change u (MvPolynomial.rename Subtype.val (MvPolynomial.X j)) = MvPolynomial.X j
      simp [u, j.property]
  have hinj : Function.Injective g := by
    have hInv : Function.LeftInverse ψ g := fun z => DFunLike.congr_fun hleft z
    exact hInv.injective
  have hGen : Set.range (TauCeti.MvPolynomial.awayXRatio (R := k) i) ⊆ g.range := by
    rintro _ ⟨j, rfl⟩
    by_cases he : j = i
    · subst j
      rw [TauCeti.MvPolynomial.awayXRatio_self]
      exact ⟨1, map_one g⟩
    · exact ⟨MvPolynomial.X ⟨j, he⟩, coordinateChartBasisHom_X i ⟨j, he⟩⟩
  have htop : (⊤ : Subalgebra k H) ≤ g.range :=
    (TauCeti.MvPolynomial.adjoin_range_awayXRatio (R := k) i).ge.trans (Algebra.adjoin_le hGen)
  have hsurj : Function.Surjective g := fun z => htop (show z ∈ (⊤ : Subalgebra k H) from trivial)
  exact AlgEquiv.ofBijective g ⟨hinj, hsurj⟩

theorem actual_projective_coordinate_chart_basis_variable (j : {j : σ // j ≠ i}) :
    projectiveCoordinateChartBasis (k := k) i (MvPolynomial.X j) =
      TauCeti.MvPolynomial.awayXRatio i j.val :=
  coordinateChartBasisHom_X i j

end
end BiranII.ProjectiveCoordinateChartBasis
