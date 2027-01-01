import BiranIINativeRuledTotalFibre
import BiranIINativeRulingFibreTwistedConvexity

/-! The actual one-parameter family in Lemma 10.4, with one fixed
native representative L of the actual marked D_0. All adjacent
systems are the actual ruling twists of L, not separately chosen
line classes or abstract dimensions. The higher zero, Euler,
finite cohomology and convexity use the literal same X and f. -/
namespace BiranII.NativeRuledMarkedLineFamily
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeRuledMarkedTower
open BiranII.NativeRuledTotalTransformEuler BiranII.NativeRuledTotalFibre
open BiranII.NativeRulingFibreTwistedConvexity
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_ruled_marked_line_family
    {k : Type u} [Field k] {h : ℕ}
    (s : projectiveLine k ⟶ nativeHirzebruchSurface k h)
    (hs : s ≫ nativeHirzebruchRuling k h = 𝟙 (projectiveLine k))
    {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {f : X ⟶ projectiveLine k} {r : ℕ}
    {T : NativeRuledTower k h X π f r}
    {S F : LineBundleClass X} {E : Fin r → LineBundleClass X}
    (hRoster : NativeRuledTotalTransformRoster k h s hs T S F E)
    (hPrior : NativeRuledTotalEulerInput k h π S F E)
    (hDom : IsDominant f) (x : ℕ) (w : Fin r → ℕ) :
    let _ : X.Over (Spec (.of k)) := ⟨π⟩
    ∃ L : InvertibleSheaf X,
      let M : ℤ → InvertibleSheaf X := nativeRulingFibreTwistedLine k f L
      mk L = nativeRuledTotalMarkedClass S F E (x:ℤ) 0 w ∧
      (∀ y, mk (M y) = nativeRuledTotalMarkedClass S F E (x:ℤ) y w) ∧
      (∀ y, 2*Module.finrank k Γ((M (y+1)).obj,⊤) ≤
        Module.finrank k Γ((M y).obj,⊤) + Module.finrank k Γ((M (y+2)).obj,⊤)) ∧
      (∀ y, 2*Scheme.Modules.eulerCharBelow k X (M y).obj 3 =
        ((x:ℤ)+1)*(2*y+2-(h:ℤ)*(x:ℤ)) - ∑ j,(w j:ℤ)*((w j:ℤ)+1)) ∧
      (∀ y d, Subsingleton (Cohomology (M y).obj (d+2))) ∧
      (∀ y d, Module.Finite k (Cohomology (M y).obj d)) ∧
      (∀ y, Scheme.Modules.eulerCharBelow k X (M y).obj 3 =
        (Module.finrank k Γ((M y).obj,⊤):ℤ) -
          (Module.finrank k (Cohomology (M y).obj 1):ℤ)) := by
  classical
  intro ov
  let _ : X.Over (Spec (.of k)) := ov
  have hFP := actual_native_ruled_total_fibre_class s hs hRoster
  unfold NativeRuledTotalEulerInput at hPrior
  obtain ⟨hInt,hProper,_hSmooth,hProj,hFormula⟩ := hPrior
  let _ : IsIntegral X := hInt
  let _ : IsProper (X ↘ Spec (.of k)) := hProper
  let _ : X.IsProjectiveOver k := hProj
  let _ : IsDominant f := hDom
  obtain ⟨L,hL⟩ := LineBundleClass.mk_surjective
    (nativeRuledTotalMarkedClass S F E (x:ℤ) 0 w)
  let M : ℤ → InvertibleSheaf X := nativeRulingFibreTwistedLine k f L
  have hClass (y : ℤ) : mk (M y) = nativeRuledTotalMarkedClass S F E (x:ℤ) y w := by
    have hC := actual_native_ruling_fibre_twisted_class k f L y
    change mk (M y) =
      mk L * (LineBundleClass.pullback f (projectiveLine.twistingSheafClass k 1))^y at hC
    rw [hL,←hFP] at hC
    rw [hC]
    unfold nativeRuledTotalMarkedClass
    simp only [zpow_zero,mul_one]
    ac_rfl
  have hConv (y : ℤ) : 2*Module.finrank k Γ((M (y+1)).obj,⊤) ≤
      Module.finrank k Γ((M y).obj,⊤) + Module.finrank k Γ((M (y+2)).obj,⊤) :=
    actual_native_ruling_fibre_twisted_sections_convex k f L y
  have hχ (y : ℤ) : 2*Scheme.Modules.eulerCharBelow k X (M y).obj 3 =
      ((x:ℤ)+1)*(2*y+2-(h:ℤ)*(x:ℤ)) - ∑ j,(w j:ℤ)*((w j:ℤ)+1) := by
    rw [←LineBundleClass.eulerCharBelow_mk k (M y) 3,hClass y]
    exact (hFormula (x:ℤ) y w).1
  have hHigh (y : ℤ) (d : ℕ) : Subsingleton (Cohomology (M y).obj (d+2)) :=
    (hFormula (x:ℤ) y w).2 (Int.natCast_nonneg x) (M y) (hClass y) d
  have hFinite (y : ℤ) (d : ℕ) : Module.Finite k (Cohomology (M y).obj d) := by
    let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (M y).obj := (M y).property
    exact Scheme.Modules.finite_cohomology_of_isProjectiveOver k (M y).obj d
  have hEuler (y : ℤ) : Scheme.Modules.eulerCharBelow k X (M y).obj 3 =
      (Module.finrank k Γ((M y).obj,⊤):ℤ) -
        (Module.finrank k (Cohomology (M y).obj 1):ℤ) := by
    let _ : Subsingleton (Cohomology (M y).obj 2) := hHigh y 0
    have hTwo : Module.finrank k (Cohomology (M y).obj 2) = 0 :=
      Module.finrank_zero_of_subsingleton
    change Scheme.Modules.eulerCharBelow k X (M y).obj (2+1) = _
    rw [Scheme.Modules.eulerCharBelow_succ k (M y).obj 2,
      Scheme.Modules.eulerCharBelow_two,hTwo,
      Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections]
    simp
  exact ⟨L,hL,hClass,hConv,hχ,hHigh,hFinite,hEuler⟩

end
end BiranII.NativeRuledMarkedLineFamily
