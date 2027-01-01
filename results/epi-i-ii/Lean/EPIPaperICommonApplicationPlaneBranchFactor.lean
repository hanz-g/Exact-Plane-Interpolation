import EPIPaperIActualOriginalPairZeroRadialWindow

/-! A factorization of both displacements suffices to compute the plane point and the directional equation -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open scoped AlgebraicGeometry Matrix
universe u
variable {K S A : Type u} [Field K] [CommRing S] [Algebra K S] [CommRing A]
variable {v : Fin 2 → K} {φ : Polys K →ₐ[K] S} {ε : S →+* K}
    {D p : S} {y : Fin 2 → S} {i : Fin 2}
local notation "B" => Polys K
structure BranchFactor (v : Fin 2 → K) (φ : Polys K →ₐ[K] S) (ε : S →+* K)
    (D p : S) (y : Fin 2 → S) : Prop where
  scalar : ∀ a, ε (algebraMap K S a) = a
  atZero : ε p = 0
  front : ε D ≠ 0
  factor : ∀ j, D * φ (ProjectiveMarks.delta v j) = p * y j

variable (d : BranchFactor v φ ε D p y)

include d in
theorem BranchFactor.point :
    ε.comp φ.toRingHom = MvPolynomial.eval v := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change ε (φ (algebraMap K B a)) = _
    rw [AlgHom.commutes,d.scalar,MvPolynomial.eval_C]
  intro i
  have w := congrArg ε (d.factor i)
  change ε (D * φ (X i - C (v i))) = ε (p*y i) at w
  rw [map_mul,map_mul,d.atZero,zero_mul] at w
  have h := (mul_eq_zero.mp w).resolve_left d.front
  rw [map_sub,map_sub,sub_eq_zero] at h
  change ε (φ (X i)) = MvPolynomial.eval v (X i)
  rw [h,eval_X]
  change ε (φ (algebraMap K B (v i))) = _
  rw [AlgHom.commutes,d.scalar]

include d in
theorem BranchFactor.ratio (α : S →+* A) (u : IsUnit (α D)) {z : A}
    (r : α (y i) * z = α (y i.rev)) :
    α (φ (ProjectiveMarks.delta v i)) * z =
      α (φ (ProjectiveMarks.delta v i.rev)) := by
  apply u.mul_left_cancel
  rw [← mul_assoc,← map_mul,d.factor,map_mul,mul_assoc,r,← map_mul,← map_mul,d.factor]

end
end EPI.Incidence.Coble.TwoWeights.Applications
