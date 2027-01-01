import EPIPaperISexticOriginalCobleOldArmComplement
import EPIPaperISexticOriginalCobleMarkedComplementVanishing
import EPIPaperIOriginalNativeOffOpenUnit

/-! Pull back the negative plane twist to the complement on the marked old component.
Identification with the global divisorial bundle is a separate step. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

def originalCobleOldPulledPlaneTwist (n : ℤ) : (OriginalCobleGluedOldArm K).Modules :=
  (pullback (originalCobleGluedOldProjection K)).obj (Proj.twistingSheaf (planeGrade K) n)

/-- The off-center restriction of the actual pullback of the true plane
negative twist has zero sections. Surjectivity is that of the native
adjunction unit on the exact isomorphic restriction, not a new basis choice. -/
theorem originalCobleOldPulledPlaneTwist_offCenter_zero
    (n : ℤ) (hn : n < 0)
    (s : Γ(originalCobleOldPulledPlaneTwist K n,
      (originalCobleGluedOldProjection K) ⁻¹ᵁ originalCobleMarkedPlaneComplement K)) : s = 0 := by
  let π := originalCobleGluedOldProjection K
  let U := originalCobleMarkedPlaneComplement K
  let M := Proj.twistingSheaf (planeGrade K) n
  let L := (pullback π).obj M
  have hOff : IsIso (π.resLE U (π ⁻¹ᵁ U) le_rfl) := by
    rw [π.resLE_eq_morphismRestrict]
    exact originalCobleGluedOldProjection_restrict_isIso K
  let A := pullbackPushforwardAdjunction π
  let η := (A.unit.app M).app U
  have hη : Function.Surjective (η : Γ(M,U) → Γ(L,π ⁻¹ᵁ U)) :=
    (EPIPaperI.OriginalNativeOffOpenUnit.native_pullback_unit_app_bijective_on_isomorphic_open
      π U hOff M U le_rfl).2
  obtain ⟨x,hx⟩ := hη (show Γ(L,π ⁻¹ᵁ U) from s)
  obtain ⟨y,hy⟩ := hη (0 : Γ(L,π ⁻¹ᵁ U))
  have hxy : x = y := (originalCobleMarkedComplement_negative_zero K n hn x).trans
    (originalCobleMarkedComplement_negative_zero K n hn y).symm
  exact hx.symm.trans ((congrArg (fun z : Γ(M,U) => η z) hxy).trans hy)

end EPIPaperISexticProj.E0AlgebraicSpecialization
