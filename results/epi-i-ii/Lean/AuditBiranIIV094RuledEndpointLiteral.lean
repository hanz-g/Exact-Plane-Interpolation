import BiranIIV094NativeRuledEndpointFinal

namespace BiranII.V094NativeRuledEndpoint.Literal
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeHirzebruchNegativeSection
open BiranII.NativeRuledMarkedTower BiranII.NativeRuledTotalTransformEuler
open BiranII.NativeRuledRealIntersection BiranII.NativeRuledEulerCanonicalStep
open BiranII.NativeRuledDistinguishedEulerCanonicalTower BiranII.NativeRuledActualUpperAdjoint
open BiranII.NativeRuledConditionalEndpointEstimate BiranII.NativeRulingFibreTwistedConvexity
open BiranII.RuledEndpointEstimate
open BiranII.NativeHirzebruchSectionEuler
open BiranII.NativeRuledFibreNef BiranII.NativeRuledSignedPrimitivePairing
open BiranII.NativeRuledTotalPicardGeneration
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section

theorem audited_actual_original_ruled_arbitrary_section_endpoint
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {h : ℕ} {X : Scheme.{0}}
    {π : X ⟶ Spec (.of k)} {f : X ⟶ projectiveLine k} {r : ℕ}
    (s : projectiveLine k ⟶ nativeHirzebruchSurface k h)
    (hs : s ≫ nativeHirzebruchRuling k h = 𝟙 (projectiveLine k))
    (hSS : let _ : (nativeHirzebruchSurface k h).Over (Spec (.of k)) :=
        ⟨nativeHirzebruchRuling k h ≫ (projectiveLine k ↘ Spec (.of k))⟩
      classIntersectionNumber k (nativeHirzebruchSurface k h)
        (nativeHirzebruchSectionClass k h s hs)
        (nativeHirzebruchSectionClass k h s hs) = -(h:ℤ))
    (T : NativeRuledTower k h X π f r) :
    let _ : X.Over (Spec (.of k)) := ⟨π⟩
    ∃ (S F : LineBundleClass X) (E : Fin r → LineBundleClass X),
      NativeRuledTotalTransformRoster k h s hs T S F E ∧
      NativeRuledEulerCanonicalInput k h π S F E ∧
      ∃ sm : SmoothOfRelativeDimension 2 π,
        let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) := sm
        ∃ (hInt : IsIntegral X) (hNoeth : AlgebraicGeometry.IsNoetherian X)
          (hProj : X.IsProjectiveOver k)
          (hFact : ∀ z : X, UniqueFactorizationMonoid (X.presheaf.stalk z))
          (hdim : topologicalKrullDim X ≤ 2),
          let _ : IsIntegral X := hInt
          let _ : AlgebraicGeometry.IsNoetherian X := hNoeth
          let _ : X.IsProjectiveOver k := hProj
          let _ : ∀ z : X, UniqueFactorizationMonoid (X.presheaf.stalk z) := hFact
          let K := X.canonicalBundle k 2
          ∀ (x : ℕ) (_hx : 0<x) (w : Fin r → ℕ),
            let A : ℝ := ∑ i,(w i:ℝ)^2
            let W : ℝ := ∑ i,(w i:ℝ)
            let p : ℝ := (r:ℝ)
            let Yminus := ruledLower (x:ℝ) (h:ℝ) A
            let Yplus := ruledUpper (x:ℝ) (h:ℝ) A W p
            let Nminus := nativeRuledRealClass S F E (x:ℝ) Yminus (fun i => (w i:ℝ))
            let Nplus := nativeRuledRealClass S F E (x:ℝ) Yplus (fun i => (w i:ℝ)) -
              (1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (mk K)
            (∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm k hdim).baseChange ℝ Nminus
              ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) →
            (∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm k hdim).baseChange ℝ Nplus
              ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) →
            ∃ L : InvertibleSheaf X,
              let M : ℤ → InvertibleSheaf X := nativeRulingFibreTwistedLine k f L
              let H : ℤ → ℕ := fun y => Module.finrank k Γ((M y).obj,⊤)
              let χ : ℤ → ℤ := fun y => Scheme.Modules.eulerCharBelow k X (M y).obj 3
              mk L = nativeRuledTotalMarkedClass S F E (x:ℤ) 0 w ∧
              (∀ y, mk (M y) = nativeRuledTotalMarkedClass S F E (x:ℤ) y w) ∧
              (∀ y, y ≤ ⌈Yminus⌉-1 → H y = 0) ∧
              (∀ y, ⌊Yplus⌋+1 ≤ y → Subsingleton (Cohomology (M y).obj 1)) ∧
              (∀ y, (χ y:ℝ) = ruledEuler (x:ℝ) (h:ℝ) A W y) ∧
              (∀ y d, Subsingleton (Cohomology (M y).obj (d+2))) ∧
              (∀ y d, Module.Finite k (Cohomology (M y).obj d)) ∧
              (∀ Y, 0 < H Y → χ Y < (H Y:ℤ) →
                2*(H Y:ℝ)-(χ Y:ℝ) ≤
                  max (W/2-A/(2*(x:ℝ))) ((W+p)/2-(A+2*W+p)/(2*((x:ℝ)+2))) ∧
                max (W/2-A/(2*(x:ℝ))) ((W+p)/2-(A+2*W+p)/(2*((x:ℝ)+2))) ≤
                  (W+p)/2-A/(2*((x:ℝ)+2))) :=
  BiranII.V094NativeRuledEndpoint.actual_original_ruled_arbitrary_section_endpoint s hs hSS T

end
end BiranII.V094NativeRuledEndpoint.Literal
