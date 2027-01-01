import EPIPaperISexticOriginalCobleActualEulerBranchPoint

/-! The actual affine polynomial contact (a,a²) is the scheme
point obtained by composing the exact branch localization point
and its localization arrow. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a := originalCobleEulerAllBranchParameter K
private abbrev L (i : ActualE0BranchIndex) := originalCobleActualEulerBranchLocalRing K i
private abbrev ε (i : ActualE0BranchIndex) : (K[X])[X] →+* K :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom (a K i)) ((a K i)^2)
private abbrev p (i : ActualE0BranchIndex) : ((K[X])[X])→+*L K i := algebraMap _ _

def originalCobleActualEulerBranchPolynomialPointArrow (i : ActualE0BranchIndex) :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of ((K[X])[X])) :=
  Spec.map (CommRingCat.ofHom (ε K i))

theorem originalCobleActualEulerBranchPolynomialPointArrow_localized
    (i : ActualE0BranchIndex) :
    Spec.map (CommRingCat.ofHom (originalCobleActualEulerBranchPointRead K i))≫
      Spec.map (CommRingCat.ofHom (p K i)) =
      originalCobleActualEulerBranchPolynomialPointArrow K i := by
  let f := p K i
  let g := originalCobleActualEulerBranchPointRead K i
  have h : g.comp f=ε K i :=
    RingHom.ext (originalCobleActualEulerBranchPointRead_polynomial K i)
  exact (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)).symm.trans
    ((congrArg Spec.map (CommRingCat.ofHom_comp f g).symm).trans
      (congrArg (fun q => Spec.map (CommRingCat.ofHom q)) h))

end EPIPaperISexticProj.E0AlgebraicSpecialization
