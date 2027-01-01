import EPIPaperISexticActualAffineImage

/-! Scheme-level factorization over the affine chart with target identified as K[U,V] via the original ratios. -/
noncomputable section
open AlgebraicGeometry CategoryTheory

namespace EPIPaperISexticProj

attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type*) [Field K]

private theorem actualImageVanishing (p : AffPlane K) (hp : p ∈ affineImageIdeal K) :
    affinePlaneMap K p = 0 :=
  RingHom.mem_ker.mp ((affineImageIdeal_exact K).le hp)

def actualImageFactorRing : AffineImageRing K →+* SrcA K :=
  Ideal.Quotient.lift (affineImageIdeal K) (affinePlaneMap K).toRingHom (actualImageVanishing K)

theorem actualImageFactorRing_injective : Function.Injective (actualImageFactorRing K) :=
  RingHom.lift_injective_of_ker_le_ideal (affineImageIdeal K) (actualImageVanishing K)
    (affineImageIdeal_exact K).symm.le

theorem actualImageFactorRing_comp :
    (actualImageFactorRing K).comp (Ideal.Quotient.mk (affineImageIdeal K)) =
      (affinePlaneMap K).toRingHom :=
  Ideal.Quotient.lift_comp_mk (affineImageIdeal K) (affinePlaneMap K).toRingHom (actualImageVanishing K)

/-- The affine ring morphism composed with the actual target-coordinate isomorphism factors
through the prime affine image quotient. -/
theorem actual_affine_scheme_factorization :
    (Spec.map (CommRingCat.ofHom (chartPullback K))) ≫
        Spec.map (CommRingCat.ofHom (planeWrite K).toRingHom) =
      Spec.map (CommRingCat.ofHom (actualImageFactorRing K)) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (affineImageIdeal K))) := by
  have hL : Spec.map (CommRingCat.ofHom (affinePlaneMap K).toRingHom) =
      Spec.map (CommRingCat.ofHom (chartPullback K)) ≫
        Spec.map (CommRingCat.ofHom (planeWrite K).toRingHom) :=
    Spec.map_comp (CommRingCat.ofHom (planeWrite K).toRingHom) (CommRingCat.ofHom (chartPullback K))
  have hR : Spec.map (CommRingCat.ofHom
      ((actualImageFactorRing K).comp (Ideal.Quotient.mk (affineImageIdeal K)))) =
      Spec.map (CommRingCat.ofHom (actualImageFactorRing K)) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (affineImageIdeal K))) :=
    Spec.map_comp (CommRingCat.ofHom (Ideal.Quotient.mk (affineImageIdeal K)))
      (CommRingCat.ofHom (actualImageFactorRing K))
  have hc : Spec.map (CommRingCat.ofHom
      ((actualImageFactorRing K).comp (Ideal.Quotient.mk (affineImageIdeal K)))) =
      Spec.map (CommRingCat.ofHom (affinePlaneMap K).toRingHom) :=
    congrArg (fun f : AffPlane K →+* SrcA K => Spec.map (CommRingCat.ofHom f))
      (actualImageFactorRing_comp K)
  exact Eq.trans (Eq.symm hL) (Eq.trans (Eq.symm hc) hR)

end EPIPaperISexticProj
