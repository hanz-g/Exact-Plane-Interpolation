import EPIActualIdealPowerNativeTransition
import EPIActualNativePullbackSections

/-! Pull back the actual included ideal as a MODULE (not the image
ideal) to a genuine closed fibre. Its power-generator transition is
the restriction of the same original regular radius ratio. In
particular the generators do not disappear when their images in the
closed structure ring are zero. -/
noncomputable section
namespace EPI.ActualNativePulledPowerIdealGeneratorTransition
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualIdealPowerNativeTransition EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_pulled_power_ideal_generator_transition
    {X Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData)
    (U₀ U₁ : X.affineOpens) (T : X.Opens) (h₀ : T ≤ U₀.val) (h₁ : T ≤ U₁.val)
    (g₀ : Γ(X,U₀.val)) (g₁ : Γ(X,U₁.val))
    (hg₀ : I.ideal U₀ = Ideal.span (Set.singleton g₀)) (hg₁ : I.ideal U₁ = Ideal.span (Set.singleton g₁))
    (r : Γ(X,T)) (m : ℕ)
    (hr : X.presheaf.map (homOfLE h₁).op g₁ = r * X.presheaf.map (homOfLE h₀).op g₀) :
    let M := (I^m).sheaf
    let N := (pullback f).obj M
    let s₀ := actualPowerIdealGeneratorSection I U₀ g₀ hg₀ m
    let s₁ := actualPowerIdealGeneratorSection I U₁ g₁ hg₁ m
    N.presheaf.map ((Opens.map f.base).map (homOfLE h₁)).op (actualNativePullSection f M U₁.val s₁) =
      (f.app T r)^m • N.presheaf.map ((Opens.map f.base).map (homOfLE h₀)).op
        (actualNativePullSection f M U₀.val s₀) := by
  let M := (I^m).sheaf
  let N := (pullback f).obj M
  let s₀ := actualPowerIdealGeneratorSection I U₀ g₀ hg₀ m
  let s₁ := actualPowerIdealGeneratorSection I U₁ g₁ hg₁ m
  let L := homOfLE h₀
  let R := homOfLE h₁
  have he := actual_power_ideal_generator_transition I U₀ U₁ T h₀ h₁ g₀ g₁ hg₀ hg₁ r m hr
  have hpow : f.app T (r^m) = (f.app T r)^m := map_pow (f.app T).hom r m
  exact (actualNativePullSection_restrict f M R s₁).symm.trans
    ((congrArg (actualNativePullSection f M T) he).trans
      ((actualNativePullSection_mul f M T (r^m) (M.presheaf.map L.op s₀)).trans
        (congrArg₂ (fun (z : Γ(Y,f ⁻¹ᵁ T)) (v : Γ(N,f ⁻¹ᵁ T)) => z • v)
          hpow (actualNativePullSection_restrict f M L s₀))))

end EPI.ActualNativePulledPowerIdealGeneratorTransition
