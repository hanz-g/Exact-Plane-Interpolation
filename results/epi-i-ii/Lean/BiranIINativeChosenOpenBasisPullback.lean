import BiranIINativeSimultaneousPulledSectionFrame

/-! Every actual chosen basis section on a native framed open stays
a basis after pullback, not merely some existentially chosen section.
The coefficient between two actual bases is an actual structure-ring
unit. This preserves the original homogeneous X0^d generator. -/
namespace BiranII.NativePulledSectionBasis
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules EPI.ActualNativePullbackSections
open EPIPaperI.CriticalNativeUnitPullbackStructural
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_chosen_open_basis_pulls
    {X Y : Scheme.{u}} (U : X.Opens) (M : X.Modules)
    (e : nativeUnit U.toScheme ≅ M.restrict U.ι)
    (s : Γ(M,U)) (hs : NativeSectionBasis M U s) (f : Y ⟶ X) :
    NativePulledSectionBasis f M U s := by
  obtain ⟨t,ht⟩ := actual_native_open_frame_has_simultaneous_pulled_basis U M e
  have ht₀ : NativeSectionBasis M U t :=
    (actual_native_open_pulled_basis_iff U U le_rfl M t).mp (ht U.ι)
  obtain ⟨a,ha⟩ := ht₀.surjective s
  obtain ⟨b,hb⟩ := hs.surjective t
  change a • t = s at ha
  change b • s = t at hb
  have hab : b * a = 1 := ht₀.injective (by
    rw [mul_smul,ha,hb,one_smul])
  have hu : IsUnit a := IsUnit.of_mul_eq_one b ((mul_comm a b).trans hab)
  let v := (f.app U).hom a
  have hv : IsUnit v := hu.map (f.app U).hom
  have hp : actualNativePullSection f M U s = v • actualNativePullSection f M U t :=
    (congrArg (actualNativePullSection f M U) ha.symm).trans (actualNativePullSection_mul f M U a t)
  change NativeSectionBasis ((pullback f).obj M) (f ⁻¹ᵁ U) (actualNativePullSection f M U s)
  rw [hp]
  let t' := actualNativePullSection f M U t
  have hT : Function.Bijective (fun c : Γ(Y,f ⁻¹ᵁ U) => c • t') := ht f
  have hMul : Function.Bijective (fun c : Γ(Y,f ⁻¹ᵁ U) => c * v) :=
    IsUnit.isUnit_iff_mulRight_bijective.mp hv
  change Function.Bijective (fun c : Γ(Y,f ⁻¹ᵁ U) => c • (v • t'))
  simpa only [Function.comp_def,mul_smul] using hT.comp hMul

end
end BiranII.NativePulledSectionBasis
