import EPIPaperISexticOriginalCobleDVRSecondEiCalibratedTargetScalarPulledValue
import EPIPaperISexticOriginalCobleDVRSecondEiCalibratedTargetScalarPlaneInverse
import EPIPaperISexticOriginalCobleDVRSecondEiCalibratedTargetScalarCompResidue

noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativePullbackSections
open EPI.ActualNativePulledFrameUnit EPI.ActualNativeLaurentChartReadback
open EPI.ActualNativeRegularProductPullback EPI.ActualNativeDoubleProductImage
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
open Stage9Native
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private theorem native_three_maps_value_to_unit
    {Z : Scheme.{u}} {M₀ M₁ M₂ : Z.Modules}
    (a₀ : M₀ ⟶ M₁) (m₀ : M₁ ⟶ M₂) (b₀ : M₂ ⟶ SheafOfModules.unit Z.ringCatSheaf)
    (U₀ : Z.Opens) (x : Γ(M₀,U₀)) (y : Γ(M₁,U₀)) (z : Γ(M₂,U₀)) (r₀ : Γ(Z,U₀))
    (ha : a₀.app U₀ x=y) (hm : m₀.app U₀ y=r₀ • z)
    (hb : b₀.app U₀ z=(1 : Γ(Z,U₀))) :
    (a₀≫m₀≫b₀).app U₀ x=r₀ := by
  change b₀.app U₀ (m₀.app U₀ (a₀.app U₀ x)) = r₀
  rw [ha,hm,b₀.app_smul,hb]
  change r₀ * (1 : Γ(Z,U₀)) = r₀
  exact mul_one r₀

theorem actual_stage9_target_scope_value (i : Fin 10) (d : ℕ) (I : Input K i d) :
    targetAssertion K I := by
  have hv : (comparison K I).hom.app (W K I) (inputSection K I) =
      ellE K I*(c K I)^(q d) :=
    native_three_maps_value_to_unit (Z := E K i)
      (M₀ := (Scheme.Modules.pullback (f K i)).obj (B K d))
      (M₁ := (Scheme.Modules.pullback (l K i)).obj (L K d))
      (M₂ := H K i d)
      ((pullbackComp (l K i) (j K)).inv.app (B K d))
      (pulledOldMap K I) (E₁ K I).inv (W K I)
      (inputSection K I) (pulledS K I) (pulledT K I) (ellE K I*(c K I)^(q d))
      (actual_stage9_iterated_input_value K i d I)
      (actual_stage9_pulled_calibrated_value K i d I)
      (actual_stage9_plane_inverse_value K i d I)
  exact hv.trans
    (congrArg (fun z => ellE K I*z^(q d)) (actual_stage9_residue_value K i d I))

end EPIPaperISexticProj.E0AlgebraicSpecialization
