import EPIPaperISexticOriginalCobleDVRSecondExtendingHomSeparated

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace AlgebraicGeometry.Scheme.Modules
open EPIPaperISexticProj.E0AlgebraicSpecialization EPI.ActualNativeHomScalar
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

theorem literal_original_second_extending_native_Hom_is_tau_adically_separated (d q t : ℕ)
    (a : originalCobleDVRSecondExtendingSource K v t ⟶
      originalCobleDVRSecondExtendingTarget K v d q) :
    letI : Module (PowerSeries K) (originalCobleDVRSecondExtendingSource K v t ⟶
        originalCobleDVRSecondExtendingTarget K v d q) :=
      actualNativeHomModule (originalCobleSecondDVRScalars K v)
        (originalCobleDVRSecondExtendingSource K v t) (originalCobleDVRSecondExtendingTarget K v d q)
    (∀ n : ℕ, ∃ b : originalCobleDVRSecondExtendingSource K v t ⟶
        originalCobleDVRSecondExtendingTarget K v d q,
      (PowerSeries.X : PowerSeries K) ^ n • b = a) →
    a = 0 :=
  originalCoble_extending_Hom_tau_adic_separated K v d q t a
