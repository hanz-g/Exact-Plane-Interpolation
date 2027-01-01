import EPIPolynomialVectorFamilies
/-! The determinant of a polynomial family of endomorphisms. Only the source needs to be finite-dimensional. -/
namespace EPI.VaryingRows
noncomputable section
set_option autoImplicit false
open Module LinearMap MvPolynomial
universe u v w z
variable {K : Type u} [Field K] {ι : Type v}
variable {V : Type w} [AddCommGroup V] [Module K V] {W : Type z} [AddCommGroup W] [Module K W]

variable [FiniteDimensional K V]

theorem det_polynomial (A : (ι → K) → V →ₗ[K] V)
    (h : ∀ v, Regular fun z => A z v) :
    ∃ p : MvPolynomial ι K, ∀ z, eval z p = LinearMap.det (A z) := by
  classical
  let b := Module.finBasis K V
  choose p hp using fun i j => ((h (b j)).linear (b.coord i)).apply
  let B : Matrix (Fin (finrank K V)) (Fin (finrank K V)) (MvPolynomial ι K) := Matrix.of p
  refine ⟨B.det,fun z => ?_⟩
  rw [RingHom.map_det,← LinearMap.det_toMatrix b]
  apply congrArg Matrix.det
  ext i j
  rw [LinearMap.toMatrix_apply]
  exact hp i j z

theorem injective_open (A : (ι → K) → V →ₗ[K] V)
    (h : ∀ v, Regular fun z => A z v) (x : ι → K) (e : A x = LinearMap.id) :
    ∃ p : MvPolynomial ι K, eval x p = 1 ∧
      ∀ z, eval z p ≠ 0 → Function.Injective (A z) := by
  obtain ⟨p,hp⟩ := det_polynomial A h
  refine ⟨p,by rw [hp,e,LinearMap.det_id],fun z t => ?_⟩
  rw [hp] at t
  let d := LinearMap.equivOfIsUnitDet (f:=A z) (isUnit_iff_ne_zero.mpr t)
  exact fun y u g => d.injective (by simp only [d,LinearMap.equivOfIsUnitDet_apply,g])

end
end EPI.VaryingRows
