import EPIActualNativePulledIdealGeneratorFrameBasis

/-! The named native frame of an actual regularly principal ideal
power is the literal power of its given generator. No arbitrary
frame choice or rescaling is introduced. -/
noncomputable section
namespace EPI.ActualNativePulledIdealGeneratorFrameBasis
open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.IdealSheafData
open EPI.ActualIdealRegularFrame EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem actual_power_generator_ideal
    {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) (a : Γ(X,U.val))
    (hI : I.ideal U = Ideal.span {a}) (t : ℕ) :
    (I^t).ideal U = Ideal.span {a^t} := by
  change (I.ideal U)^t = _
  rw [hI]
  exact Ideal.span_singleton_pow a t

def actualNativeIdealPowerGeneratorFrame
    {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) (a : Γ(X,U.val))
    (ha : IsRegular a) (hI : I.ideal U = Ideal.span {a}) (t : ℕ) :
    O U.val.toScheme ≅ (I^t).sheaf.restrict U.val.ι :=
  generatorOpenIso (I^t) U (a^t) (ha.pow t).left
    (actual_power_generator_ideal I U a hI t) U.val le_rfl

theorem actual_native_ideal_power_generator_frame_included_value
    {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) (a : Γ(X,U.val))
    (ha : IsRegular a) (hI : I.ideal U = Ideal.span {a}) (t : ℕ) :
    (I^t).sheafι.app U.val
      (ambientCompatibleFrameSection (I^t).sheaf U.val
        (actualNativeIdealPowerGeneratorFrame I U a ha hI t)) = a^t := by
  have h := actual_native_generatorOpenIso_ambient_section_eq (I^t) U (a^t) (ha.pow t).left
    (actual_power_generator_ideal I U a hI t)
  exact (congrArg ((I^t).sheafι.app U.val).hom h).trans ((I^t).sheafι_app_sectionMk _ _)

end EPI.ActualNativePulledIdealGeneratorFrameBasis
