import EPIActualNativePulledIdealPowerFrameOverlap

/-! Compare a chosen actual ideal power frame on a larger affine
chart with a chosen actual generator on the smaller affine chart.
The reference section is the actual smaller-chart frame itself. -/
noncomputable section
namespace EPI.ActualNativePulledIdealPowerFrameOverlap
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_native_pulled_ideal_power_frame_ambient_restriction
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData)
    (U₀ U₁ : Y.affineOpens) (h : U₀.val ≤ U₁.val)
    (g₀ : Γ(Y,U₀.val)) (g₁ : Γ(Y,U₁.val))
    (hr₀ : IsSMulRegular Γ(Y,U₀.val) g₀) (hr₁ : IsSMulRegular Γ(Y,U₁.val) g₁)
    (hI₀ : I.ideal U₀ = Ideal.span (Set.singleton g₀))
    (hI₁ : I.ideal U₁ = Ideal.span (Set.singleton g₁))
    (r : Γ(Y,U₀.val)) (n : ℕ)
    (he : Y.presheaf.map (homOfLE h).op g₁ = r*g₀) :
    let M := (I^n).sheaf
    let P := (pullback f).obj M
    P.presheaf.map ((Opens.map f.base).map (homOfLE h)).op
      (ambientCompatibleFrameSection P (f ⁻¹ᵁ U₁.val)
        (pullbackOpenFrame f U₁.val M (actualIdealPowerChartFrame I U₁ g₁ hr₁ hI₁ n))) =
      f.app U₀.val (r^n) • ambientCompatibleFrameSection P (f ⁻¹ᵁ U₀.val)
          (pullbackOpenFrame f U₀.val M (actualIdealPowerChartFrame I U₀ g₀ hr₀ hI₀ n)) := by
  let i : U₀.val ⟶ U₀.val := homOfLE le_rfl
  have hi : i = 𝟙 U₀.val := Subsingleton.elim _ _
  have hG : Y.presheaf.map i.op g₀ = g₀ := by
    rw [hi,op_id]
    exact ConcreteCategory.congr_hom (Y.presheaf.map_id (op U₀.val)) g₀
  have h' := actual_native_pulled_ideal_power_frame_ambient_overlap f I U₀ U₁ U₀.val le_rfl h
    g₀ g₁ hr₀ hr₁ hI₀ hI₁ r n (he.trans (congrArg (r * ·) hG).symm)
  let P := (pullback f).obj (I^n).sheaf
  let V := f ⁻¹ᵁ U₀.val
  have hj : (Opens.map f.base).map i = 𝟙 V := Subsingleton.elim _ _
  let z := ambientCompatibleFrameSection P V
    (pullbackOpenFrame f U₀.val (I^n).sheaf (actualIdealPowerChartFrame I U₀ g₀ hr₀ hI₀ n))
  have hZ : P.presheaf.map ((Opens.map f.base).map i).op z = z := by
    rw [hj,op_id]
    exact ConcreteCategory.congr_hom (P.presheaf.map_id (op V)) z
  exact h'.trans (congrArg (f.app U₀.val (r^n) • ·) hZ)

end EPI.ActualNativePulledIdealPowerFrameOverlap
