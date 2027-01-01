import BiranIINativeRuledMarkedLineFamily
import BiranIINativeRuledLowerEndpoint
import BiranIIRuledEndpointEstimate

/-! On a single marked ruled surface, the lower nef endpoint, Euler characteristic and adjacent
convexity leave one upper hypothesis, the vanishing of H¹ at and above the top cutoff. -/
namespace BiranII.NativeRuledConditionalEndpointEstimate
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeRuledMarkedTower
open BiranII.NativeRuledTotalTransformEuler BiranII.NativeRuledRealIntersection
open BiranII.NativeRuledMarkedLineFamily BiranII.NativeRuledLowerEndpoint
open BiranII.NativeRulingFibreTwistedConvexity BiranII.RuledEndpointEstimate
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_ruled_conditional_endpoint_estimate
    {k : Type u} [Field k] {h : ℕ}
    (s : projectiveLine k ⟶ nativeHirzebruchSurface k h)
    (hs : s ≫ nativeHirzebruchRuling k h = 𝟙 (projectiveLine k))
    {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {f : X ⟶ projectiveLine k} {r : ℕ}
    {T : NativeRuledTower k h X π f r}
    {S F : LineBundleClass X} {E : Fin r → LineBundleClass X}
    (hRoster : NativeRuledTotalTransformRoster k h s hs T S F E)
    (hPrior : NativeRuledTotalEulerInput k h π S F E)
    (hDom : IsDominant f) :
    let _ : X.Over (Spec (.of k)) := ⟨π⟩
    ∃ (hInt : IsIntegral X) (hNoeth : AlgebraicGeometry.IsNoetherian X)
      (hProj : X.IsProjectiveOver k)
      (hFact : ∀ z : X, UniqueFactorizationMonoid (X.presheaf.stalk z))
      (hdim : topologicalKrullDim X ≤ 2),
      let _ : IsIntegral X := hInt
      let _ : AlgebraicGeometry.IsNoetherian X := hNoeth
      let _ : X.IsProjectiveOver k := hProj
      let _ : ∀ z : X, UniqueFactorizationMonoid (X.presheaf.stalk z) := hFact
      ∀ (x : ℕ) (_hx : 0<x) (w : Fin r → ℕ),
        let A : ℝ := ∑ i,(w i:ℝ)^2
        let W : ℝ := ∑ i,(w i:ℝ)
        let p : ℝ := (r:ℝ)
        let Yminus := ruledLower (x:ℝ) (h:ℝ) A
        let Yplus := ruledUpper (x:ℝ) (h:ℝ) A W p
        let N := nativeRuledRealClass S F E (x:ℝ) Yminus (fun i => (w i:ℝ))
        (∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm k hdim).baseChange ℝ N
          ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) →
        ∃ L : InvertibleSheaf X,
          let M : ℤ → InvertibleSheaf X := nativeRulingFibreTwistedLine k f L
          let H : ℤ → ℕ := fun y => Module.finrank k Γ((M y).obj,⊤)
          let χ : ℤ → ℤ := fun y => Scheme.Modules.eulerCharBelow k X (M y).obj 3
          mk L = nativeRuledTotalMarkedClass S F E (x:ℤ) 0 w ∧
          (∀ y, mk (M y) = nativeRuledTotalMarkedClass S F E (x:ℤ) y w) ∧
          (∀ y, y ≤ ⌈Yminus⌉-1 → H y = 0) ∧
          (∀ y, 2*H (y+1) ≤ H y+H (y+2)) ∧
          (∀ y, (χ y:ℝ) = ruledEuler (x:ℝ) (h:ℝ) A W y) ∧
          (∀ y d, Subsingleton (Cohomology (M y).obj (d+2))) ∧
          (∀ y d, Module.Finite k (Cohomology (M y).obj d)) ∧
          ((∀ y, ⌊Yplus⌋+1 ≤ y → Subsingleton (Cohomology (M y).obj 1)) →
            ∀ Y, 0 < H Y → χ Y < (H Y:ℤ) →
              2*(H Y:ℝ)-(χ Y:ℝ) ≤
                max (W/2-A/(2*(x:ℝ))) ((W+p)/2-(A+2*W+p)/(2*((x:ℝ)+2))) ∧
              max (W/2-A/(2*(x:ℝ))) ((W+p)/2-(A+2*W+p)/(2*((x:ℝ)+2))) ≤
                (W+p)/2-A/(2*((x:ℝ)+2))) := by
  classical
  intro ov
  let _ : X.Over (Spec (.of k)) := ov
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hLower⟩ :=
    actual_native_ruled_lower_endpoint π S F E hPrior
  refine ⟨hInt,hNoeth,hProj,hFact,hdim,?_⟩
  intro intX noethX projX factX x hx w A W p Yminus Yplus N hNef
  let _ : IsIntegral X := intX
  let _ : AlgebraicGeometry.IsNoetherian X := noethX
  let _ : X.IsProjectiveOver k := projX
  let _ : ∀ z : X, UniqueFactorizationMonoid (X.presheaf.stalk z) := factX
  obtain ⟨L,hL,hClass,hConv,hχ,hHigh,hFinite,hEuler⟩ :=
    actual_native_ruled_marked_line_family s hs hRoster hPrior hDom x w
  let M : ℤ → InvertibleSheaf X := nativeRulingFibreTwistedLine k f L
  let H : ℤ → ℕ := fun y => Module.finrank k Γ((M y).obj,⊤)
  let χ : ℤ → ℤ := fun y => Scheme.Modules.eulerCharBelow k X (M y).obj 3
  have hEmpty (y : ℤ) (hy : y ≤ ⌈Yminus⌉-1) : H y = 0 := by
    let _ : Subsingleton Γ((M y).obj,⊤) :=
      hLower x hx w y hNef hy (M y) (hClass y)
    exact Module.finrank_zero_of_subsingleton
  have hCost : ((∑ j,(w j:ℤ)*((w j:ℤ)+1) : ℤ):ℝ) = A+W := by
    push_cast
    dsimp only [A,W]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hRealEuler (y : ℤ) : (χ y:ℝ) = ruledEuler (x:ℝ) (h:ℝ) A W y := by
    have hh := congrArg (fun z : ℤ => (z:ℝ)) (hχ y)
    change ((2*χ y:ℤ):ℝ) =
      (((((x:ℤ)+1)*(2*y+2-(h:ℤ)*(x:ℤ)) -
        ∑ j,(w j:ℤ)*((w j:ℤ)+1)):ℤ):ℝ) at hh
    rw [Int.cast_sub,hCost] at hh
    push_cast at hh
    unfold ruledEuler
    nlinarith only [hh]
  refine ⟨L,hL,hClass,hEmpty,hConv,hRealEuler,hHigh,hFinite,?_⟩
  intro hUpper Y hPos hSpecial
  have hRegular (y : ℤ) (hy : ⌊Yplus⌋+1 ≤ y) :
      (H y:ℝ) = ruledEuler (x:ℝ) (h:ℝ) A W y := by
    let _ : Subsingleton (Cohomology (M y).obj 1) := hUpper y hy
    have hOne : Module.finrank k (Cohomology (M y).obj 1) = 0 :=
      Module.finrank_zero_of_subsingleton
    have hEq : χ y = (H y:ℤ) := by
      change Scheme.Modules.eulerCharBelow k X (M y).obj 3 =
        (Module.finrank k Γ((M y).obj,⊤):ℤ)
      rw [hEuler y,hOne]
      simp [M]
    have hEqR := congrArg (fun z : ℤ => (z:ℝ)) hEq
    change (χ y:ℝ) = ((H y:ℤ):ℝ) at hEqR
    push_cast at hEqR
    exact hEqR.symm.trans (hRealEuler y)
  have hxR : (0:ℝ)<(x:ℝ) := by exact_mod_cast hx
  have hA : 0 ≤ A := by
    dsimp only [A]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg (w i:ℝ))
  have hW : 0 ≤ W := by
    dsimp only [W]
    exact Finset.sum_nonneg (fun i _ => Nat.cast_nonneg (w i))
  have hp : 0 ≤ p := Nat.cast_nonneg r
  have hSpecialR : (χ Y:ℝ)<(H Y:ℝ) := by exact_mod_cast hSpecial
  rw [hRealEuler Y] at hSpecialR
  rw [hRealEuler Y]
  exact ruled_endpoint_estimate H (x:ℝ) (h:ℝ) A W p hxR hA hW hp
    hConv hEmpty hRegular Y hPos hSpecialR

end
end BiranII.NativeRuledConditionalEndpointEstimate
