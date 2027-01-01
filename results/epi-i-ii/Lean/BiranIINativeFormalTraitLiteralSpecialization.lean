import BiranIINativeFormalTraitResidueBetti

/-! Specialize the residue-field Betti inequality at the generic and closed points of the complete trait. The final theorem supplies the specialization hypothesis hSpec. -/
namespace BiranII.NativeFormalTraitLiteralSpecialization
open AlgebraicGeometry CategoryTheory TopologicalSpace
open BiranII.NativeFormalTraitResidueBetti
open EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "PS" => (PowerSeries k)
local notation "Kη" => (FractionRing PS)

theorem actual_native_formal_trait_literal_betti_of_residue_specialization
    {X : Scheme.{u}} (rA : X ⟶ Spec (CommRingCat.of PS))
    (MA : X.Modules) (hP : IsProper rA) (hM : HasNativeCofinalFrames MA)
    (hSpec : ∀ (n : ℕ) (q q' : PrimeSpectrum PS), q ⤳ q' →
      nativeScalarFibreBetti PS q.asIdeal.ResidueField rA MA
        (algebraMap PS q.asIdeal.ResidueField) n ≤
      nativeScalarFibreBetti PS q'.asIdeal.ResidueField rA MA
        (algebraMap PS q'.asIdeal.ResidueField) n) :
    ∀ n : ℕ, nativeScalarFibreBetti PS Kη rA MA (algebraMap PS Kη) n ≤
      nativeScalarFibreBetti PS k rA MA PowerSeries.constantCoeff n := by
  let _ : IsProper rA := hP
  intro n
  let q₀ := IsLocalRing.closedPoint PS
  let qη : PrimeSpectrum PS := ⊥
  obtain ⟨h0,hη⟩ := actual_native_formal_trait_residue_betti k rA MA hM n
  calc
    _ = nativeScalarFibreBetti PS qη.asIdeal.ResidueField rA MA
      (algebraMap PS qη.asIdeal.ResidueField) n := hη
    _ ≤ nativeScalarFibreBetti PS q₀.asIdeal.ResidueField rA MA
      (algebraMap PS q₀.asIdeal.ResidueField) n :=
      hSpec n qη q₀ (IsLocalRing.specializes_closedPoint qη)
    _ = _ := h0.symm

end
end BiranII.NativeFormalTraitLiteralSpecialization
