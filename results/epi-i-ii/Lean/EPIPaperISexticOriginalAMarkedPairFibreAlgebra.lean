import EPIPaperISexticOriginalAMarkedPairFibreKernel

/-! A fixed-kernel quotient comparison, then specialization to the genuine ordered fibre. -/
noncomputable section
open scoped Polynomial
namespace EPIPaperISexticProj

open E0AlgebraicSpecialization
open scoped OriginalANormalizationActions
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

section FixedKernel
variable {k A B : Type u} [CommSemiring k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]

private def fibreEquivOfSurj (f : A →ₐ[k] B) (I : Ideal A)
    (h : I = RingHom.ker f.toRingHom) (hs : Function.Surjective f) :
    (A ⧸ I) ≃ₐ[k] B :=
  (Ideal.quotientEquivAlgOfEq k h).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := f) hs)

private theorem fibreEquivOfSurj_mk (f : A →ₐ[k] B) (I : Ideal A)
    (h : I = RingHom.ker f.toRingHom) (hs : Function.Surjective f) (a : A) :
    fibreEquivOfSurj f I h hs (Ideal.Quotient.mk I a) = f a := by
  change Ideal.quotientKerAlgEquivOfSurjective (f := f) hs
    (Ideal.quotientEquivAlgOfEq k h (Ideal.Quotient.mk I a)) = f a
  let e : (A ⧸ RingHom.ker f.toRingHom) ≃ₐ[k] B :=
    Ideal.quotientKerAlgEquivOfSurjective (f := f) hs
  have hMk : Ideal.quotientEquivAlgOfEq k h (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk (RingHom.ker f.toRingHom) a :=
    Ideal.quotientEquivAlgOfEq_mk k h a
  exact (congrArg e hMk).trans (Ideal.quotientKerAlgEquivOfSurjective_mk (f := f) hs a)

end FixedKernel

/-- The fibre coordinate algebra, with its canonical quotient presentation. -/
def originalAMarkedPairFibreEquiv (i : ActualE0PairIndex) :
    (SrcA K ⧸ (imagePoint K i).asIdeal.map (actualImageFactorRing K)) ≃ₐ[K] K × K :=
  fibreEquivOfSurj (k := K) (A := SrcA K) (B := K × K)
    (originalAMarkedPairEval K i) ((imagePoint K i).asIdeal.map (actualImageFactorRing K))
    (originalAMarkedPairEval_ker K i).symm (originalAMarkedPairEval_surjective K i)

theorem originalAMarkedPairFibreEquiv_mk (i : ActualE0PairIndex) (b : SrcA K) :
    originalAMarkedPairFibreEquiv K i
      (Ideal.Quotient.mk ((imagePoint K i).asIdeal.map (actualImageFactorRing K)) b) =
      (originalOrderedABranchRead K (false, i) b, originalOrderedABranchRead K (true, i) b) :=
  fibreEquivOfSurj_mk (k := K) (A := SrcA K) (B := K × K)
    (originalAMarkedPairEval K i) ((imagePoint K i).asIdeal.map (actualImageFactorRing K))
    (originalAMarkedPairEval_ker K i).symm (originalAMarkedPairEval_surjective K i) b

end EPIPaperISexticProj
