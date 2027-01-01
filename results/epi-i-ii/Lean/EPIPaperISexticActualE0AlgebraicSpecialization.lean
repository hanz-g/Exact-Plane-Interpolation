import EPI.RosterAlgebraic
import EPIPaperISexticActualE0FiveLiftImageSeparation

/-! Specialize the original E0 affine image and actual first-order maps using
Alpha's exact characteristic-zero model. No alternative lifting proof and
no claim about the homogeneous quotient or ordinary nodes. -/
noncomputable section

open AlgebraicGeometry CategoryTheory
open EPIPaperISexticProj

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev a (i : ActualE0PairIndex) : K :=
  EPI.Roster.embed K (EPI.Roster.model.left i)

private abbrev b (i : ActualE0PairIndex) : K :=
  EPI.Roster.embed K (EPI.Roster.model.right i)

private theorem a_unit (i : ActualE0PairIndex) : IsUnit (a K i) :=
  EPI.Roster.model.left_unit (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i

private theorem b_unit (i : ActualE0PairIndex) : IsUnit (b K i) :=
  EPI.Roster.model.right_unit (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i

def imagePoint (i : ActualE0PairIndex) : PrimeSpectrum (AffineImageRing K) :=
  EPI.Roster.model.affineImagePoint (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i

theorem imagePoint_asIdeal (i : ActualE0PairIndex) :
    (imagePoint K i).asIdeal =
      RingHom.ker (actualAffineImageParamRead K (a K i) (a_unit K i)) :=
  EPI.Roster.model.affineImagePoint_asIdeal (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i

theorem ten_distinct : Function.Injective (imagePoint K) :=
  EPI.Roster.model.ten_affineImage_points_injective
    (EPI.Roster.embed K) (EPI.Roster.embed_injective K)

theorem twenty_squares :
    Function.Injective (fun t : Bool × (Fin 2 × Fin 5) =>
      (EPI.Roster.embed K (EPI.Roster.model.branch t))^2) :=
  EPI.Roster.model_separated K

theorem pair_same_image (i : ActualE0PairIndex) :
    Spec.map (CommRingCat.ofHom (paramAtA (RingHom.id K) (a_unit K i))) ≫
        Spec.map (CommRingCat.ofHom (actualImageFactorRing K)) =
    Spec.map (CommRingCat.ofHom (paramAtA (RingHom.id K) (b_unit K i))) ≫
        Spec.map (CommRingCat.ofHom (actualImageFactorRing K)) :=
  EPI.Roster.model.pair_on_affineImage (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i

theorem pair_tangent_det_nonzero (i : ActualE0PairIndex) :
    actualAffineImageJetCoefficient K (a K i) (a_unit K i) 0 *
        actualAffineImageJetCoefficient K (b K i) (b_unit K i) 1 -
      actualAffineImageJetCoefficient K (b K i) (b_unit K i) 0 *
        actualAffineImageJetCoefficient K (a K i) (a_unit K i) 1 ≠ 0 :=
  EPI.Roster.model.pair_tangent_det_nonzero (EPI.Roster.embed K)
    (EPI.Roster.embed_injective K) i

end EPIPaperISexticProj.E0AlgebraicSpecialization
