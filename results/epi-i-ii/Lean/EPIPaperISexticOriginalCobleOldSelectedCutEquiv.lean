import EPICobleReesSeparatorCutEquiv
import EPIPaperISexticOriginalCobleOldSeparatorPrincipalResidual
import EPIPaperISexticOriginalCobleAffineCenterMarkedCut

/-! Apply the genuine separator chart equivalence to the same old
ten-center chart and the same one-mark native chart in original order. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry BiranII
open EPIPaperI.ActualPlaneChartZero EPIOneMarkedRees EPIOneMarkedRees.Overlap
open scoped AlgebraicGeometry

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev awayCoefficient {A : Type u} [CommRing A] (d : A) : A →+* Localization.Away d :=
  algebraMap A (Localization.Away d)

private abbrev point (i : Fin 10) := originalCobleAffineOrderedMark K i
private abbrev mark (i : Fin 10) := markedIdeal (point K i)
private abbrev oldCenter := OriginalCobleOldCoordinateCenter K
private abbrev nativeIndex (i : Fin 10) (j : Fin 2) : actualReesIndex (mark K i) :=
  ⟨markedGenerator (point K i) j, markedGenerator_mem (point K i) j,
    (EPIOneMarkedRees.Overlap.Fractions.markedGenerator_prime (point K i) j).ne_zero⟩
private abbrev nativeCut (i : Fin 10) (j : Fin 2) (s : Poly₂ K) :=
  Localization.Away (nativeCoeff (point K i) j s)

variable (i : Fin 10) (j : Fin 2) (t : actualReesIndex (oldCenter K)) (s : Poly₂ K)
variable (hs : s ≠ 0) (ht : t.val = s * markedGenerator (point K i) j)
variable (hI : (oldCenter K).map (algebraMap (Poly₂ K) (Localization.Away s)) =
  (mark K i).map (algebraMap (Poly₂ K) (Localization.Away s)))

include hs ht hI

private theorem cutData :
    EPI.CobleReesSeparatorCut.Comparison (oldCenter K) (mark K i) t (nativeIndex K i j) s :=
  ⟨hs,ht,hI⟩

def originalCobleOldSelectedCutEquiv :
    OriginalCobleOldSelectedCutRing K t s ≃+* nativeCut K i j s := by
  let e : EPI.CobleReesSeparatorCut.Cut (oldCenter K) t s ≃+*
      EPI.CobleReesSeparatorCut.Cut (mark K i) (nativeIndex K i j) s :=
    @EPI.CobleReesSeparatorCut.compareEquiv (Poly₂ K)
      (inferInstance : CommRing (Poly₂ K)) (inferInstance : IsDomain (Poly₂ K))
      (oldCenter K) (mark K i) t (nativeIndex K i j) s (cutData K i j t s hs ht hI)
  exact e

theorem originalCobleOldSelectedCutEquiv_coeff (x : Poly₂ K) :
    originalCobleOldSelectedCutEquiv K i j t s hs ht hI
      (originalCobleOldSelectedCutMap K t s
        (algebraMap (Poly₂ K) (OriginalCobleOldReesChartRing K t) x)) =
      awayCoefficient (A := NativeChart (point K i) j)
        (nativeCoeff (point K i) j s) (nativeCoeff (point K i) j x) :=
  EPI.CobleReesSeparatorCut.compareEquiv_coeff (cutData K i j t s hs ht hI) x

theorem originalCobleOldSelectedCutEquiv_symm_coeff (x : Poly₂ K) :
    (originalCobleOldSelectedCutEquiv K i j t s hs ht hI).symm
      (awayCoefficient (A := NativeChart (point K i) j)
        (nativeCoeff (point K i) j s) (nativeCoeff (point K i) j x)) =
      originalCobleOldSelectedCutMap K t s
        (algebraMap (Poly₂ K) (OriginalCobleOldReesChartRing K t) x) :=
  EPI.CobleReesSeparatorCut.compareEquiv_symm_coeff (cutData K i j t s hs ht hI) x

end EPIPaperISexticProj.E0AlgebraicSpecialization
