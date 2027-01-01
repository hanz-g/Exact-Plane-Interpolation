import EPIPaperISexticOriginalCobleDVRSecondEiCalibratedTargetScalarOldValue
import EPIPaperISexticOriginalCobleDVRSecondEiCalibratedTargetScalarScalarMap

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
private theorem native_pullback_map_frame_scalar
    {X Y : Scheme.{u}} (f₀ : X ⟶ Y) (M₀ N₀ : Y.Modules) (m : M₀ ⟶ N₀)
    (U₀ : Y.Opens) (a₀ : SheafOfModules.unit U₀.toScheme.ringCatSheaf ≅ M₀.restrict U₀.ι)
    (b₀ : SheafOfModules.unit U₀.toScheme.ringCatSheaf ≅ N₀.restrict U₀.ι) (r₀ : Γ(Y,U₀))
    (h₀ : m.app U₀ (ambientCompatibleFrameSection M₀ U₀ a₀) =
      r₀ • ambientCompatibleFrameSection N₀ U₀ b₀) :
    ((Scheme.Modules.pullback f₀).map m).app (f₀ ⁻¹ᵁ U₀)
      (ambientCompatibleFrameSection ((Scheme.Modules.pullback f₀).obj M₀) (f₀ ⁻¹ᵁ U₀)
        (pullbackOpenFrame f₀ U₀ M₀ a₀)) =
      f₀.app U₀ r₀ • ambientCompatibleFrameSection ((Scheme.Modules.pullback f₀).obj N₀) (f₀ ⁻¹ᵁ U₀)
        (pullbackOpenFrame f₀ U₀ N₀ b₀) := by
  let V : X.Opens := f₀ ⁻¹ᵁ U₀
  let F : Y.Modules ⥤ X.Modules := Scheme.Modules.pullback f₀
  let sa : Γ(M₀,U₀) := ambientCompatibleFrameSection M₀ U₀ a₀
  let sb : Γ(N₀,U₀) := ambientCompatibleFrameSection N₀ U₀ b₀
  let c : Γ(X,V) := f₀.app U₀ r₀
  have ha := actual_pullback_open_frame_ambient_section f₀ U₀ M₀ a₀
  have hb := actual_pullback_open_frame_ambient_section f₀ U₀ N₀ b₀
  exact (congrArg ((F.map m).app V).hom ha).trans
    ((actual_native_pull_section_map f₀ m U₀ sa).trans
      ((congrArg (actualNativePullSection f₀ N₀ U₀) h₀).trans
        ((actualNativePullSection_mul f₀ N₀ U₀ r₀ sb).trans
          (congrArg (fun z : Γ(F.obj N₀,V) => c • z) hb.symm))))

theorem actual_stage9_pulled_calibrated_value (i : Fin 10) (d : ℕ) (I : Input K i d) :
    (pulledOldMap K I).app (W K I) (pulledS K I) =
      (ellE K I*(c K I)^(q d)) • pulledT K I := by
  let cMap : Γ(E K i,W K I) := (l K i).app (V K I) (ellV K I*(aV K I)^(q d))
  let cVal : Γ(E K i,W K I) := ellE K I*(c K I)^(q d)
  have hMap : cMap=cVal := actual_stage9_structural_scalar_map K i d I
  have h : (pulledOldMap K I).app (W K I) (pulledS K I) = cMap • pulledT K I :=
    native_pullback_map_frame_scalar (l K i) (L K d) (N₀ K d) (E₀ K I).hom
      (V K I) (b₀ K I) (b₁ K I) (ellV K I*(aV K I)^(q d))
      (actual_stage9_old_calibrated_value K i d I)
  exact h.trans (congrArg (fun r : Γ(E K i,W K I) => r • pulledT K I) hMap)

end EPIPaperISexticProj.E0AlgebraicSpecialization
