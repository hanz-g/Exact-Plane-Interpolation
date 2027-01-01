import BiranIIReesChartPrincipal

/-! The canonical ring map out of the genuine homogeneous degree-zero
Rees chart localized at the original coefficient s. No ring is substituted
for that source; the affine blowup only supplies its universal property. -/
namespace EPI.CobleReesSeparatorCut
open BiranII
noncomputable section

universe u
variable {R : Type u} [CommRing R]

abbrev Cut (I : Ideal R) (a : actualReesIndex I) (s : R) :=
  Localization.Away (algebraMap R (actualReesChart I a) s)

abbrev includeChart (I : Ideal R) (a : actualReesIndex I) (s : R) :
    actualReesChart I a →+* Cut I a s :=
  algebraMap _ _

abbrev coefficient (I : Ideal R) (a : actualReesIndex I) (s : R) :
    R →+* Cut I a s :=
  (includeChart I a s).comp (algebraMap R (actualReesChart I a))

abbrev FractionChart (I : Ideal R) (a : actualReesIndex I) :=
  ↥(I.affineBlowup a.val (Localization.Away a.val))

def nativeToFractionChart (I : Ideal R) (a : actualReesIndex I) :
    actualReesChart I a ≃ₐ[R] FractionChart I a :=
  reesAlgebra.awayEquivAffineBlowup (Localization.Away a.val) a.property.1

theorem nativeToFractionChart_coeff (I : Ideal R) (a : actualReesIndex I) (x : R) :
    nativeToFractionChart I a (algebraMap R (actualReesChart I a) x) =
      algebraMap R (FractionChart I a) x :=
  (nativeToFractionChart I a).commutes x

private def fractionLiftAlg {D : Type u} [CommRing D] [Algebra R D]
    (I : Ideal R) (a : actualReesIndex I)
    (hI : I.map (algebraMap R D) ≤ Ideal.span {algebraMap R D a.val})
    (ha : IsLeftRegular (algebraMap R D a.val)) : FractionChart I a →ₐ[R] D :=
  Ideal.affineBlowupLift I a.val (Localization.Away a.val) hI ha

private def nativeLift {D : Type u} [CommRing D] (I : Ideal R) (a : actualReesIndex I)
    (f : R →+* D) (hI : I.map f ≤ Ideal.span {f a.val}) (ha : IsLeftRegular (f a.val)) :
    actualReesChart I a →+* D := by
  let _ : Algebra R D := f.toAlgebra
  exact ((fractionLiftAlg I a hI ha).comp (nativeToFractionChart I a).toAlgHom).toRingHom

private theorem nativeLift_coeff {D : Type u} [CommRing D] (I : Ideal R) (a : actualReesIndex I)
    (f : R →+* D) (hI : I.map f ≤ Ideal.span {f a.val}) (ha : IsLeftRegular (f a.val)) (x : R) :
    nativeLift I a f hI ha (algebraMap R (actualReesChart I a) x) = f x := by
  let _ : Algebra R D := f.toAlgebra
  let g := (fractionLiftAlg I a hI ha).comp (nativeToFractionChart I a).toAlgHom
  change g (algebraMap R (actualReesChart I a) x) = algebraMap R D x
  exact g.commutes x

def lift {D : Type u} [CommRing D] (I : Ideal R) (a : actualReesIndex I) (s : R)
    (f : R →+* D) (hI : I.map f ≤ Ideal.span {f a.val}) (ha : IsLeftRegular (f a.val))
    (hs : IsUnit (f s)) : Cut I a s →+* D :=
  IsLocalization.Away.lift (S := Cut I a s) (g := nativeLift I a f hI ha)
    (algebraMap R (actualReesChart I a) s) (by rw [nativeLift_coeff]; exact hs)

theorem lift_coeff {D : Type u} [CommRing D] (I : Ideal R) (a : actualReesIndex I) (s : R)
    (f : R →+* D) (hI : I.map f ≤ Ideal.span {f a.val}) (ha : IsLeftRegular (f a.val))
    (hs : IsUnit (f s)) (x : R) :
    lift I a s f hI ha hs (coefficient I a s x) = f x :=
  (IsLocalization.Away.lift_eq (S := Cut I a s) (g := nativeLift I a f hI ha)
    (algebraMap R (actualReesChart I a) s) _
      (algebraMap R (actualReesChart I a) x)).trans (nativeLift_coeff I a f hI ha x)

end
end EPI.CobleReesSeparatorCut
