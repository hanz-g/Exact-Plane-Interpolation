import EPIPaperISexticOriginalCobleDVRSecondGenericNativeHomComparison
import EPIActualNativeNestedIdealPowersProductIso
import EPIActualNativeIdealTimesModuleNamedTensorIso
import EPIActualNativeSameLineSectionsHomLinear

/-! The first actual generic Hom computed by the degeneration has
the same-field section space of the true marked ideal-times-plane
twist of multiplicity m, when m+t=2q. The second projection and
generic Hom injection then use exactly this native section space. -/
noncomputable section
namespace EPI.ActualNativeFrameTransport
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.Modules
open EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_native_cofinal_frames_restrict_open {X : Scheme.{u}} (U : X.Opens)
    (M : X.Modules) (hM : HasNativeCofinalFrames M) :
    HasNativeCofinalFrames (M.restrict U.ι) := by
  let e := (restrictFunctorIsoPullback U.ι).app M
  have h := pullback_hasNativeCofinalFrames U.ι M hM
  intro T x hx
  obtain ⟨V,hV,hxV,⟨g⟩⟩ := h T x hx
  exact ⟨V,hV,hxV,⟨g ≪≫ (restrictFunctor V.ι).mapIso e.symm⟩⟩

end EPI.ActualNativeFrameTransport

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport EPI.ActualNativeRegularIdealPullback
open EPI.ActualNativeDoubleProductImage EPI.ActualSiteTensorSection EPI.ActualNativeHomScalar
open EPI.ActualNativeExplicitScalarTop BiranII.LiteralOpenTensorRestriction
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev V := originalCobleDVRFirstGenericOpen K v
private abbrev J := originalCobleDVRFirstMarkedExceptionalIdeal K v
private abbrev M (d : ℕ) := originalCobleDVRFirstPulledPlaneTwist K v d
private abbrev C (d m : ℕ) := originalCobleDVRFirstMarkedPlaneTwist K v d m
private abbrev A (t : ℕ) := ((J K v)^t).sheaf.restrict (V K v).ι
private abbrev B (d q : ℕ) := (C K v d (2*q)).restrict (V K v).ι
private abbrev Cg (d m : ℕ) := (C K v d m).restrict (V K v).ι
private abbrev a := originalCobleFirstGenericFieldScalars K v
private abbrev L := FractionRing (PowerSeries K)

private theorem true_first_J_regular : RegularPrincipalAroundEveryPoint (J K v) := by
  simpa only [pow_one] using originalCobleDVRFirstMarkedExceptionalPower_regularPrincipal_everywhere K v 1

theorem original_coble_first_native_marked_tensor_sum (d m t q : ℕ) (hm : m+t=2*q) :
    Nonempty (siteTensor (C K v d m) ((J K v)^t).sheaf ≅ C K v d (2*q)) := by
  have hM : HasNativeCofinalFrames (M K v d) :=
    pullback_hasNativeCofinalFrames (originalCobleDVRFirstProjection K v) _
      (originalCobleDVRPlaneTwist_hasNativeCofinalFrames K (d : ℤ))
  have hC : HasNativeCofinalFrames (C K v d m) :=
    originalCobleDVRFirstMarkedPlaneTwist_hasNativeCofinalFrames K v d m
  obtain ⟨e,_⟩ := exists_native_nested_ideal_powers_same_insertion (J K v) (M K v d)
    (true_first_J_regular K v) hM m t
  let c := TauCeti.SheafOfModules.tensorProductComm (F K v).sheaf (C K v d m) ((J K v)^t).sheaf
  let e' := actualNativeIdealTimesModuleNamedTensorIso ((J K v)^t) (C K v d m) hC
  exact ⟨c ≪≫ e' ≪≫ e ≪≫ eqToIso (congrArg (C K v d) hm)⟩

abbrev originalCobleFirstGenericMarkedSectionsModule (d m : ℕ) :
    Module (L K) Γ(Cg K v d m,⊤) := actualNativeTopModule (a K v) (Cg K v d m)

theorem original_coble_first_actual_generic_marked_sections_Hom_linear_equiv (d m t q : ℕ) (hm : m+t=2*q) :
    letI := originalCobleFirstGenericMarkedSectionsModule K v d m
    letI := originalCobleFirstGenericMarkedHomModule K v d q t
    Nonempty (Γ(Cg K v d m,⊤) ≃ₗ[L K] (A K v t ⟶ B K v d q)) := by
  let _ := originalCobleFirstGenericMarkedSectionsModule K v d m
  let _ := originalCobleFirstGenericMarkedHomModule K v d q t
  let C₀ := Cg K v d m
  let A₀ := A K v t
  let _ : Module (L K) (A₀ ⟶ siteTensor C₀ A₀) :=
    actualNativeHomModule (a K v) A₀ (siteTensor C₀ A₀)
  have hC : HasNativeCofinalFrames C₀ :=
    actual_native_cofinal_frames_restrict_open (V K v) (C K v d m)
      (originalCobleDVRFirstMarkedPlaneTwist_hasNativeCofinalFrames K v d m)
  have hA : HasNativeCofinalFrames A₀ :=
    actual_native_cofinal_frames_restrict_open (V K v) ((J K v)^t).sheaf
      (ideal_hasNativeCofinalFrames ((J K v)^t)
        (originalCobleDVRFirstMarkedExceptionalPower_regularPrincipal_everywhere K v t))
  obtain ⟨e₀⟩ := original_coble_first_native_marked_tensor_sum K v d m t q hm
  let E : siteTensor C₀ A₀ ≅ B K v d q :=
    (actualLiteralOpenRestrictTensorIso (V K v) (C K v d m) ((J K v)^t).sheaf).symm ≪≫
      (restrictFunctor (V K v).ι).mapIso e₀
  obtain ⟨e⟩ := actual_native_sections_same_line_tensor_Hom_linear_equiv (a K v) C₀ A₀ hC hA
  let f := actualNativeHomLinearIsoConjugation (a K v) (Iso.refl A₀) E
  exact ⟨e.trans f⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
