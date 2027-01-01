import EPIPaperICommonLiftTensorFrame

/-! Prescribe the factor of the exceptional ideal exactly on an affine open. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualIdealRegularFrame EPI.ActualOpenModuleFrame
open EPI.ActualNativePulledIdealGeneratorFrameBasis
open Hartogs BinaryFrame
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N : X.Modules} {I : X.IdealSheafData} {U V : X.Opens}


theorem regular_frame (h : I.IsEffectiveCartier) (a : IsAffineOpen U)
    (r : Γ(X,U)) (p : I.ideal ⟨U,a⟩ = Ideal.span {r}) :
    ∃ b : LineFrame I.sheaf U, I.sheafι.app U b.section₀ = r := by
  let T : X.affineOpens := ⟨U,a⟩
  have k := h.isSMulRegular_of_ideal_eq_span_singleton p
  let f := generatorOpenIso I T r k p U le_rfl
  let b : LineFrame I.sheaf U :=
    ⟨ambientCompatibleFrameSection _ _ f,fun V j =>
      ambientCompatibleFrameSection_bijective _ _ f V j.le⟩
  have l : b.section₀ = generatorSection I T r p :=
    actual_native_generatorOpenIso_ambient_section_eq I T r k p
  exact ⟨b,by rw [l]; exact I.sheafι_app_sectionMk _ _⟩

theorem twisted_frame (h : I.IsEffectiveCartier) (a : IsAffineOpen U)
    (r : Γ(X,U)) (p : I.ideal ⟨U,a⟩ = Ideal.span {r}) (e : LineFrame M U) :
    ∃ b : LineFrame (M ⊗ I.sheaf) U,
      (includeIdeal M I).app U b.section₀ = r • e.section₀ := by
  obtain ⟨b,t⟩ := regular_frame h a r p
  exact ⟨together e b,(included e b).trans (congrArg (fun x : Γ(X,U) => x • e.section₀) t)⟩

end
end EPI.Incidence.Coble.TwoWeights.Lift
