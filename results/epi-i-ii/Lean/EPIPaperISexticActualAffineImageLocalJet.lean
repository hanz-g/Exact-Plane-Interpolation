import EPIPaperISexticActualAffineImageE0CotangentMap

/-! Extend the two actual E0 affine-image jets at their common prime.
There is one literal local ring, chosen by the original affine augmentation. -/
noncomputable section

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

instance actualAffineE0PointIdeal_prime (a : K) (u : IsUnit a) :
    (actualAffineE0PointIdeal K a u).IsPrime :=
  RingHom.ker_isPrime (actualAffineImageParamRead K a u)

abbrev ActualE0LocalRing (a : K) (u : IsUnit a) :=
  Localization.AtPrime (actualAffineE0PointIdeal K a u)

private theorem read_denom_nonzero (a : K) (u : IsUnit a)
    (s : (actualAffineE0PointIdeal K a u).primeCompl) :
    actualAffineImageParamRead K a u s ≠ 0 :=
  fun hz => s.property (RingHom.mem_ker.mpr hz)

def actualAffineE0LocalRead (a : K) (u : IsUnit a) :
    ActualE0LocalRing K a u →+* K :=
  IsLocalization.lift (M := (actualAffineE0PointIdeal K a u).primeCompl)
    (S := ActualE0LocalRing K a u)
    (g := actualAffineImageParamRead K a u)
    (fun s => isUnit_iff_ne_zero.mpr (read_denom_nonzero K a u s))

theorem actualAffineE0LocalRead_base (a : K) (u : IsUnit a) :
    (actualAffineE0LocalRead K a u).comp
      (algebraMap (AffineImageRing K) (ActualE0LocalRing K a u)) =
      actualAffineImageParamRead K a u :=
  IsLocalization.lift_comp _

theorem actualAffineE0LocalRead_scalar (a : K) (u : IsUnit a) (x : K) :
    actualAffineE0LocalRead K a u (algebraMap K (ActualE0LocalRing K a u) x) = x := by
  rw [IsScalarTower.algebraMap_apply K (AffineImageRing K) (ActualE0LocalRing K a u)]
  exact (RingHom.congr_fun (actualAffineE0LocalRead_base K a u)
    (algebraMap K (AffineImageRing K) x)).trans (actualAffineImageParamRead_scalar K a u x)

theorem actualAffineE0LocalRead_ker (a : K) (u : IsUnit a) :
    RingHom.ker (actualAffineE0LocalRead K a u) =
      IsLocalRing.maximalIdeal (ActualE0LocalRing K a u) := by
  apply (Localization.AtPrime.eq_maximalIdeal_iff_under_eq
    (I := actualAffineE0PointIdeal K a u)).mp
  change Ideal.comap (algebraMap (AffineImageRing K) (ActualE0LocalRing K a u))
      (RingHom.ker (actualAffineE0LocalRead K a u)) =
    RingHom.ker (actualAffineImageParamRead K a u)
  apply Ideal.ext
  intro x
  change actualAffineE0LocalRead K a u (algebraMap (AffineImageRing K)
      (ActualE0LocalRing K a u) x) = 0 ↔ actualAffineImageParamRead K a u x = 0
  have h : actualAffineE0LocalRead K a u (algebraMap (AffineImageRing K)
      (ActualE0LocalRing K a u) x) = actualAffineImageParamRead K a u x :=
    RingHom.congr_fun (actualAffineE0LocalRead_base K a u) x
  rw [h]

variable (a b : K) (u : IsUnit a) (v : IsUnit b)

private theorem jet_denom_unit
    (h : actualAffineImageParamRead K b v = actualAffineImageParamRead K a u)
    (s : (actualAffineE0PointIdeal K a u).primeCompl) :
    IsUnit (actualAffineImageParamJet K b v s) := by
  apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
  have hf : (actualAffineImageParamJet K b v s).fst = actualAffineImageParamRead K a u s :=
    (RingHom.congr_fun (actualAffineImageParamJet_reduce K b v) (s : AffineImageRing K)).trans
      (RingHom.congr_fun h (s : AffineImageRing K))
  exact isUnit_iff_ne_zero.mpr (fun hz => read_denom_nonzero K a u s (hf.symm.trans hz))

def actualAffineE0LocalJet
    (h : actualAffineImageParamRead K b v = actualAffineImageParamRead K a u) :
    ActualE0LocalRing K a u →+* TrivSqZeroExt K K :=
  IsLocalization.lift (M := (actualAffineE0PointIdeal K a u).primeCompl)
    (S := ActualE0LocalRing K a u) (g := actualAffineImageParamJet K b v)
    (jet_denom_unit K a b u v h)

theorem actualAffineE0LocalJet_base
    (h : actualAffineImageParamRead K b v = actualAffineImageParamRead K a u) :
    (actualAffineE0LocalJet K a b u v h).comp
      (algebraMap (AffineImageRing K) (ActualE0LocalRing K a u)) =
      actualAffineImageParamJet K b v :=
  IsLocalization.lift_comp _

theorem actualAffineE0LocalJet_scalar
    (h : actualAffineImageParamRead K b v = actualAffineImageParamRead K a u) (x : K) :
    actualAffineE0LocalJet K a b u v h (algebraMap K (ActualE0LocalRing K a u) x) =
      algebraMap K (TrivSqZeroExt K K) x := by
  rw [IsScalarTower.algebraMap_apply K (AffineImageRing K) (ActualE0LocalRing K a u)]
  exact (RingHom.congr_fun (actualAffineE0LocalJet_base K a b u v h)
      (algebraMap K (AffineImageRing K) x)).trans (actualAffineImageParamJet_scalar K b v x)

theorem actualAffineE0LocalJet_reduce
    (h : actualAffineImageParamRead K b v = actualAffineImageParamRead K a u) :
    (TrivSqZeroExt.fstHom K K K).toRingHom.comp (actualAffineE0LocalJet K a b u v h) =
      actualAffineE0LocalRead K a u := by
  apply IsLocalization.ringHom_ext (actualAffineE0PointIdeal K a u).primeCompl
  rw [RingHom.comp_assoc, actualAffineE0LocalJet_base, actualAffineE0LocalRead_base]
  exact (actualAffineImageParamJet_reduce K b v).trans h

end EPIPaperISexticProj
