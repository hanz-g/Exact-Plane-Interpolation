import EPIPaperISexticOriginalCobleWActualTargetNamedLine
import EPIPaperISexticOriginalCobleDVRSecondActualWNamedHZeroCellCoordinate
import EPIPaperISexticOriginalCobleWActualNamedHomTopLinearOfIso
import EPIActualNativeSameLineSectionsHomLinear

/-! Actual W extending Hom K-linear comparison to named sections
from same original abstract source/target line objects only.
This does not assert independently chosen physical frame coefficients. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeHomScalar EPI.ActualNativeExplicitScalarTop EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev kW := originalActualGlobalFieldScalar K (originalCobleSecondWToK K (v K))
private abbrev Dn (h : ℤ) (q : ℕ) := originalCobleWNamedBidegreeLine K (v K) (z K) h q
private abbrev sourceDeg (t : ℕ) := -((20*t : ℕ) : ℤ)
private abbrev targetDeg (d : ℕ) := ((6*d : ℕ) : ℤ)-((38*(d/6) : ℕ) : ℤ)
private abbrev H (d t : ℕ) := originalCobleWNativeExtendingHomDegree d t

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_named_Hom_linear_through_objects (d t : ℕ) :
    letI : Module K (A K (v K) t ⟶ B K (v K) d) := originalCobleExtensionWHomModule K (v K) d t
    letI : Module K Γ(D K (v K) (z K) d t,⊤) := actualNativeTopModule (kW K) (D K (v K) (z K) d t)
    Nonempty ((A K (v K) t ⟶ B K (v K) d) ≃ₗ[K] Γ(D K (v K) (z K) d t,⊤)) := by
  let L := Dn K (sourceDeg t) 0
  let M := D K (v K) (z K) d t
  let eS : A K (v K) t ≅ L :=
    originalCobleDVRSecondWNativeSourceSignedIso K (v K) t ≪≫
      originalCobleWNamedHorizontalPullbackIso K (v K) (z K) (sourceDeg t)
  obtain ⟨eB⟩ := original_Coble_W_actual_extending_target_named_line K d (d/6)
  let eT := originalCobleWNamedBidegreeTensorIso K (v K) (z K) (H d t) (d/6) (sourceDeg t) 0
  have hDegree : H d t+sourceDeg t=targetDeg d := by
    dsimp [H,sourceDeg,targetDeg,originalCobleWNativeExtendingHomDegree]
    omega
  let eD : Dn K (H d t+sourceDeg t) (d/6+0) ≅ Dn K (targetDeg d) (d/6) :=
    eqToIso (congrArg (fun n : ℤ => Dn K n (d/6)) hDegree)
  let e : siteTensor M L ≅ B K (v K) d := eT ≪≫ eD ≪≫ eB.symm
  let _ : Module K (A K (v K) t ⟶ B K (v K) d) := originalCobleExtensionWHomModule K (v K) d t
  let _ : Module K Γ(M,⊤) := actualNativeTopModule (kW K) M
  let _ : Module K (L ⟶ siteTensor M L) := actualNativeHomModule (kW K) L (siteTensor M L)
  obtain ⟨eH⟩ := actual_native_sections_same_line_tensor_Hom_linear_equiv (kW K) M L
    (original_actual_W_named_line_has_frames K (H d t) (d/6))
    (original_actual_W_named_line_has_frames K (sourceDeg t) 0)
  let eConj := actualNativeHomLinearIsoConjugation (kW K) eS e
  exact ⟨(eH.trans eConj).symm⟩
end EPIPaperISexticProj.E0AlgebraicSpecialization
