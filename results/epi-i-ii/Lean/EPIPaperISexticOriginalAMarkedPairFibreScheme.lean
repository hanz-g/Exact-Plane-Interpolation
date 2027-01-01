import EPICommRingPushoutOfSurjKernel
import EPIPaperISexticOriginalAMarkedPairFibreAlgebra
import EPIPaperISexticOriginalY0MarkedFieldPoint

/-! The two normalized branch values give a Cartesian square over the
literal marked K-point in the genuine original affine A chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev originalAMarkedFibreDiagonal : K →+* K × K :=
  (RingHom.id K).prod (RingHom.id K)

theorem originalAMarkedPairFibre_isPullback (i : ActualE0PairIndex) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (originalAMarkedPairEval K i).toRingHom))
      (Spec.map (CommRingCat.ofHom (originalAMarkedFibreDiagonal K)))
      (Spec.map (CommRingCat.ofHom (actualImageFactorRing K)))
      (Spec.map (CommRingCat.ofHom (originalY0MarkedAffineRead K i))) := by
  let f := CommRingCat.ofHom (actualImageFactorRing K)
  let r := CommRingCat.ofHom (originalY0MarkedAffineRead K i)
  let e := CommRingCat.ofHom (originalAMarkedPairEval K i).toRingHom
  let d := CommRingCat.ofHom (originalAMarkedFibreDiagonal K)
  have hr : RingHom.ker r.hom = (imagePoint K i).asIdeal :=
    originalAMarkedResidue_ker K i
  have hk : RingHom.ker e.hom = (RingHom.ker r.hom).map f.hom :=
    (originalAMarkedPairEval_ker K i).trans (congrArg (Ideal.map f.hom) hr).symm
  have hw : f ≫ e = r ≫ d := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change (originalOrderedABranchRead K (false, i) (actualImageFactorRing K a),
      originalOrderedABranchRead K (true, i) (actualImageFactorRing K a)) =
      (originalY0MarkedAffineRead K i a, originalY0MarkedAffineRead K i a)
    exact Prod.ext rfl (originalANormalization_pairRead K i a).symm
  exact isPullback_SpecMap_of_isPushout f r e d
    (EPI.CommRingPushoutOfSurjKernel.isPushout f r e d
      (originalY0MarkedAffineRead_surjective K i)
      (originalAMarkedPairEval_surjective K i) hk hw)

end EPIPaperISexticProj.E0AlgebraicSpecialization
