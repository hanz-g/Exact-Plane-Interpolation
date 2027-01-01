import EPIPaperISexticOriginalCobleOldArmNativeH0Linear
import EPIPaperIOriginalFixedDegreeFormsEquiv

/-! The actual polynomial model, not just a number or a vector of coefficients:
a literal bounded weighted polynomial is sent to the native H⁰ section whose
actual kernel inclusion is the pullback of its original degree-D form. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open EPIPaperI.ActualPlaneChartZero.NativeScheme (planeX₀)
open EPIPaperI.ActualPlaneInfinityLead (clearedHomogenization)
open EPIPaperI.ActualPlaneFixedDegreeSection
open EPIPaperI.OriginalX0PulledSectionNaturality
open EPIPaperI.OriginalGlobalHomogeneousClosedAtSites
open EPIPaperI.OriginalReverseH0NativeKernel
open EPIPaperI.OriginalAtSitesNativeH0Linear (originalGlobalScalar)
open EPIPaperI.OriginalFixedDegreeFormsEquiv

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev OriginalCobleBoundedWeightedPolynomials (n : Fin 10 → ℕ) (D : ℕ) :=
  EPI.PolynomialJet.system n (originalCobleOldJetRoster K) D

def originalCobleBoundedPolynomialDegreeForm (n : Fin 10 → ℕ) (D : ℕ)
    (P : OriginalCobleBoundedWeightedPolynomials K n D) :
    EPIPaperI.ActualPlaneChartZero.grade K D :=
  originalFixedDegreeFormsEquiv K D ⟨P.val, by
    rw [MvPolynomial.mem_restrictTotalDegree]
    exact ((EPI.PolynomialJet.mem_system n (originalCobleOldJetRoster K) D P.val).1 P.property).1⟩

theorem originalCobleBoundedPolynomialDegreeForm_value (n : Fin 10 → ℕ) (D : ℕ)
    (P : OriginalCobleBoundedWeightedPolynomials K n D) :
    (originalCobleBoundedPolynomialDegreeForm K n D P).val =
      (planeX₀ K) ^ (D - P.val.totalDegree) * clearedHomogenization K P.val :=
  originalFixedDegreeFormsEquiv_apply K D _

theorem originalCobleBoundedPolynomial_nativeH0_linearEquiv (n : Fin 10 → ℕ) (D : ℕ) :
    let π := originalCobleGluedOldProjection K
    let J := originalCobleOldActualFibreProduct K n
    letI : Module K (OriginalCobleOldNativeH0 K n D) :=
      Module.compHom _ (originalGlobalScalar π)
    ∃ E : OriginalCobleBoundedWeightedPolynomials K n D ≃ₗ[K] OriginalCobleOldNativeH0 K n D,
      ∀ P, let F := originalCobleBoundedPolynomialDegreeForm K n D P
        (kernel.ι (closedUnit π J D)).app (⊤ : (OriginalCobleGluedOldArm K).Opens) (E P) =
          pulledHomogeneous π D F.val F.property := by
  let π := originalCobleGluedOldProjection K
  let J := originalCobleOldActualFibreProduct K n
  let p := originalCobleOldJetRoster K
  let hp : Function.Injective p := originalCobleFinTenPlaneCoordinate_pair_injective K
  let : Module K (OriginalCobleOldNativeH0 K n D) := Module.compHom _ (originalGlobalScalar π)
  let EW := EPI.PolynomialJet.systemEquiv n p D
  obtain ⟨e, hπ, hI, hW, E, _, hE⟩ := originalCobleGluedOldArm_nativeH0_linearEquiv K n D
  refine ⟨EW.symm.trans E, fun P => ?_⟩
  let c := EW.symm P
  let F := originalCobleBoundedPolynomialDegreeForm K n D P
  let q := closedUnit π J D
  let T : (OriginalCobleGluedOldArm K).Opens := ⊤
  let inc := (kernel.ι q).app T
  have hc : EPI.PolynomialJet.polynomial K (D + 1) c.val = P.val :=
    (EPI.PolynomialJet.systemEquiv_apply n p D c).symm.trans
      (congrArg (fun P' : OriginalCobleBoundedWeightedPolynomials K n D => P'.val)
        (EW.apply_symm_apply P))
  let H := EPI.PolynomialJet.polynomial K (D + 1) c.val
  let G : EPIPaperI.ActualPlaneChartZero.grade K D :=
    ⟨fixedHomogenization K D H, fixedHomogenization_mem K D H
      (EPI.PolynomialJet.polynomial_degree c.val)⟩
  have hGF : G = F := Subtype.ext
    ((congrArg (fixedHomogenization K D) hc).trans
      (originalCobleBoundedPolynomialDegreeForm_value K n D P).symm)
  have hInc : inc (E c) = pulledFixedDegreeSection π D c.val :=
    (congrArg (fun s : OriginalCobleOldNativeH0 K n D => inc s) (hE c)).trans
      (originalAtSites_to_native_H0_inclusion π J p n e hπ hI hp hW D c)
  change inc (E c) = pulledHomogeneous π D F.val F.property
  exact hInc.trans
    (congrArg (fun z : EPIPaperI.ActualPlaneChartZero.grade K D =>
      pulledHomogeneous π D z.val z.property) hGF)

end
end EPIPaperISexticProj.E0AlgebraicSpecialization
