import EPIPaperISexticOriginalAMarkedPairFibreScheme
import EPIPaperISexticOriginalCobleStrictTransformAChart

/-! Actual scheme-theoretic fibres of the same Γ→Q over the original
marked K-points. The canonical map into the A source chart is the ordered
two-branch evaluation, and the map to Spec K is the diagonal. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalCobleActualStrictTransform_markedFibre_cartesian (i : ActualE0PairIndex) :
    ∃ g : Spec (CommRingCat.of (SrcA K)) ⟶ OriginalCobleActualStrictTransform K,
      IsPullback
        (Spec.map (CommRingCat.ofHom (originalAMarkedPairEval K i).toRingHom) ≫ g)
        (Spec.map (CommRingCat.ofHom (originalAMarkedFibreDiagonal K)))
        (originalCobleActualStrictTransformToCurve K)
        (originalY0MarkedFieldPoint K i) := by
  obtain ⟨g,H⟩ := originalCobleStrictTransform_A_cartesian_exists K
  exact ⟨g, (originalAMarkedPairFibre_isPullback K i).paste_horiz H.flip⟩

def originalCobleActualStrictTransform_markedFibreIso (i : ActualE0PairIndex) :
    Spec (CommRingCat.of (K × K)) ≅
      pullback (originalCobleActualStrictTransformToCurve K) (originalY0MarkedFieldPoint K i) :=
  (Classical.choose_spec (originalCobleActualStrictTransform_markedFibre_cartesian K i)).isoPullback

end EPIPaperISexticProj.E0AlgebraicSpecialization
