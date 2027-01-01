import EPIPaperISexticOriginalCobleOldDoubleProductSexticIso
import EPIPaperISexticOriginalCobleDVRSecondExtendingTargetOldProducts

/-! Close the genuine eB on the canonical old component: transport
the actual nested product with the exact degree sum, then use the
literal original F^q common-insertion iso. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativeRegularProductPullback
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

theorem originalCobleDVRSecondExtendingTarget_actual_old_iso (d q varpi : ℕ)
    (hd : d = varpi + 6*q) :
    Nonempty ((pullback (originalCobleDVRSecondCentralOldInclusion K v)).obj
      ((pullback (originalCobleDVRSecondCentralToGlobal K v)).obj
        (originalCobleDVRSecondExtendingTarget K v d q)) ≅
      (pullback (originalCobleGluedOldProjection K)).obj
        (Proj.twistingSheaf (planeGrade K) (varpi : ℤ))) := by
  obtain ⟨eB⟩ := originalCobleDVRSecondExtendingTarget_old_actual_two_ideal_times K v d q
  obtain ⟨eF,_⟩ := originalCobleOldDoubleProduct_iso_via_actual_sextic_power K q varpi
  let T (n : ℤ) := product ((originalCobleStrictTransformIdeal K)^q)
    (product ((originalCobleOldExceptionalIdeal K)^(2*q)) (originalCobleOldNativePulledTwistInt K n))
  have hd' : (d : ℤ) = (varpi : ℤ) + ((6*q : ℕ) : ℤ) :=
    (congrArg (fun n : ℕ => (n : ℤ)) hd).trans (Nat.cast_add varpi (6*q))
  let eD : T (d : ℤ) ≅ T ((varpi : ℤ) + ((6*q : ℕ) : ℤ)) :=
    eqToIso (congrArg T hd')
  exact ⟨eB ≪≫ eD ≪≫ eF⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
