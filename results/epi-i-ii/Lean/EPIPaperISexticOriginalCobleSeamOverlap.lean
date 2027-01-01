import EPIPaperISexticOriginalCobleSeamChart
import Mathlib.RingTheory.Localization.Away.Basic

/-! Paper I §13.3: the actual overlap of the two displayed affine
balanced-pencil models. This identifies their equations after the indicated
coordinate transition; it does not construct the original marked DVR family. -/
noncomputable section
namespace EPIPaperISexticProj
open Polynomial
universe u
variable (K : Type u) [Field K]

local instance originalCobleSeamOverlapCommRing : CommRing (OriginalCobleSeamRing K) :=
  inferInstanceAs (CommRing (Polynomial (Polynomial (Polynomial K))))

def originalCobleSeamY : OriginalCobleSeamRing K :=
  Polynomial.C (Polynomial.C (Polynomial.X : K[X]))

def originalCobleSeamZ : OriginalCobleSeamRing K :=
  Polynomial.C (Polynomial.X : OriginalCobleSeamBase K)

def originalCobleSeamOverlapDen : OriginalCobleSeamRing K :=
  originalCobleSeamY K * originalCobleSeamZ K

abbrev OriginalCobleSeamOverlap :=
  Localization.Away (originalCobleSeamOverlapDen K)

def originalCobleSeamOverlapMap :
    OriginalCobleSeamRing K →+* OriginalCobleSeamOverlap K := algebraMap _ _

theorem originalCobleSeamGraph_map {S : Type*} [CommRing S]
    (j : OriginalCobleSeamRing K →+* S) :
    j (Polynomial.C (originalCobleSeamGraph K)) =
      j (originalCobleSeamZ K) - (j (originalCobleSeamY K))^2 := by
  simp only [originalCobleSeamGraph, originalCobleSeamY, originalCobleSeamZ, map_sub, map_pow]

def originalCobleSeamComplementY : OriginalCobleSeamOverlap K :=
  originalCobleSeamOverlapMap K (originalCobleSeamZ K) *
    IsLocalization.Away.invSelf (originalCobleSeamOverlapDen K)

def originalCobleSeamComplementZ : OriginalCobleSeamOverlap K :=
  originalCobleSeamOverlapMap K (originalCobleSeamY K) *
    IsLocalization.Away.invSelf (originalCobleSeamOverlapDen K)

def originalCobleSeamComplementV : OriginalCobleSeamOverlap K :=
  (originalCobleSeamOverlapMap K (originalCobleSeamY K))^2 *
    originalCobleSeamOverlapMap K (originalCobleSeamZ K) *
    originalCobleSeamOverlapMap K Polynomial.X

theorem originalCobleSeamComplementY_inverse :
    originalCobleSeamOverlapMap K (originalCobleSeamY K) *
      originalCobleSeamComplementY K = 1 := by
  let j := originalCobleSeamOverlapMap K
  let a : OriginalCobleSeamOverlap K := j (originalCobleSeamY K)
  let b : OriginalCobleSeamOverlap K := j (originalCobleSeamZ K)
  let e : OriginalCobleSeamOverlap K := IsLocalization.Away.invSelf (originalCobleSeamOverlapDen K)
  have hprod : j (originalCobleSeamOverlapDen K) = a*b :=
    map_mul j (originalCobleSeamY K) (originalCobleSeamZ K)
  have he : j (originalCobleSeamOverlapDen K) * e = 1 :=
    IsLocalization.Away.mul_invSelf (S := OriginalCobleSeamOverlap K)
      (originalCobleSeamOverlapDen K)
  change a*(b*e) = 1
  exact (mul_assoc a b e).symm.trans
    ((congrArg (fun q : OriginalCobleSeamOverlap K => q*e) hprod.symm).trans he)

theorem originalCobleSeamComplementZ_inverse :
    originalCobleSeamOverlapMap K (originalCobleSeamZ K) *
      originalCobleSeamComplementZ K = 1 := by
  let j := originalCobleSeamOverlapMap K
  let a : OriginalCobleSeamOverlap K := j (originalCobleSeamY K)
  let b : OriginalCobleSeamOverlap K := j (originalCobleSeamZ K)
  let e : OriginalCobleSeamOverlap K := IsLocalization.Away.invSelf (originalCobleSeamOverlapDen K)
  have hprod : j (originalCobleSeamOverlapDen K) = a*b :=
    map_mul j (originalCobleSeamY K) (originalCobleSeamZ K)
  have he : j (originalCobleSeamOverlapDen K) * e = 1 :=
    IsLocalization.Away.mul_invSelf (S := OriginalCobleSeamOverlap K)
      (originalCobleSeamOverlapDen K)
  change b*(a*e) = 1
  exact (mul_assoc b a e).symm.trans
    ((congrArg (fun q : OriginalCobleSeamOverlap K => q*e)
      ((mul_comm b a).trans hprod.symm)).trans he)

/-- On the genuine indicated localization YZ ≠ 0, the complementary
balanced chart coordinates turn the local special-fiber equation into
exactly its negative, not only its radical. -/
theorem originalCobleSeamComplement_equation :
    (originalCobleSeamComplementZ K - (originalCobleSeamComplementY K)^2) *
      originalCobleSeamComplementV K =
        -(originalCobleSeamOverlapMap K (Polynomial.C (originalCobleSeamGraph K) * Polynomial.X)) := by
  let j := originalCobleSeamOverlapMap K
  let y := j (originalCobleSeamY K)
  let z := j (originalCobleSeamZ K)
  let v := j Polynomial.X
  let Y := originalCobleSeamComplementY K
  let Z := originalCobleSeamComplementZ K
  have hy : y*Y = 1 := originalCobleSeamComplementY_inverse K
  have hz : z*Z = 1 := originalCobleSeamComplementZ_inverse K
  have hgraph : j (Polynomial.C (originalCobleSeamGraph K)) = z-y^2 :=
    originalCobleSeamGraph_map K j
  change (Z-Y^2)*(y^2*z*v) = -(j (Polynomial.C (originalCobleSeamGraph K)*Polynomial.X))
  calc
    (Z-Y^2)*(y^2*z*v) = (y^2*(z*Z)-(y*Y)^2*z)*v := by ring
    _ = -((z-y^2)*v) := by rw [hz,hy]; ring
    _ = -(j (Polynomial.C (originalCobleSeamGraph K)*Polynomial.X)) :=
      congrArg (fun x : OriginalCobleSeamOverlap K => -x)
        ((map_mul j (Polynomial.C (originalCobleSeamGraph K)) Polynomial.X).trans
          (congrArg (fun x : OriginalCobleSeamOverlap K => x*v) hgraph)).symm

end EPIPaperISexticProj
