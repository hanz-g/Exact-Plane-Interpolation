import BiranIIV094AnySectionCanonical
import BiranIINativeRuledActualUpperAdjoint
import BiranIINativeRuledConditionalEndpointEstimate
import BiranIINativeRuledFibreNef
import BiranIINativeRuledSignedPrimitivePairing
import BiranIINativeRuledTotalPicardGeneration
import EPIPaperICommonAdjointRuledInputs094

/-! II 10.4. An arbitrary section with the printed self-intersection.
The upper vanishing is proved on the same finite tower of marked blowups. -/
namespace BiranII.V094NativeRuledEndpoint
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
open BiranII.NativeRuledTotalPicardGeneration EPI.Incidence.Adjoint
open EPI.Incidence.Coble.GeometricNef (betti betti_mk)
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_original_ruled_arbitrary_section_endpoint_any_characteristic
    {k : Type u} [Field k] [IsAlgClosed k] {h : ℕ} {X : Scheme.{u}}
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
                  (W+p)/2-A/(2*((x:ℝ)+2))) := by
  classical
  intro ov
  let _ : X.Over (Spec (.of k)) := ov
  obtain ⟨S,F,E,hRoster,_,_,hDom,_⟩ :=
    actual_native_ruled_finite_marked_tower_euler s hs hSS T
  have hPrior := BiranII.V094AnySection.canonical_on_roster s hs hSS hRoster
  obtain ⟨sm,hInt,hNoeth,hProj,hFact,hdim,hUpper⟩ :=
    actual_native_ruled_actual_upper_adjoint s hs hRoster hPrior hDom
  obtain ⟨_hInt',_hNoeth',_hProj',_hFact',_hdim',hBound⟩ :=
    actual_native_ruled_conditional_endpoint_estimate s hs hRoster hPrior.1 hDom
  refine ⟨S,F,E,hRoster,hPrior,sm,hInt,hNoeth,hProj,hFact,hdim,?_⟩
  intro intX noethX projX factX K x hx w A W p Yminus Yplus Nminus Nplus hNefMinus hNefPlus
  let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) := sm
  let _ : IsIntegral X := intX
  let _ : AlgebraicGeometry.IsNoetherian X := noethX
  let _ : X.IsProjectiveOver k := projX
  let _ : ∀ z : X, UniqueFactorizationMonoid (X.presheaf.stalk z) := factX
  let _ : SmoothOfRelativeDimension 2 π := sm
  have dim : topologicalKrullDim X = 2 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension π (n:=2)
  have gen := actual_native_ruled_total_picard_generation s hs hRoster
  have gram : RuledGram k h S F E :=
    actual_native_ruled_signed_primitive_pairing π S F E hPrior.1
  obtain ⟨_,_,_,_,_,nf⟩ := actual_native_ruled_total_fibre_nef s hs hRoster hPrior.1 hDom
  obtain ⟨_,hK⟩ := hPrior.2
  have test := ruled_test dim h S F E (mk K) hK gen gram (fun η => (nf η).1)
  have rr := hPrior.1.2.2.2.2
  have two : betti k (1 : LineBundleClass X) 2 = 0 := by
    let V := InvertibleSheaf.trivial X
    have z := (rr 0 0 0).2 le_rfl V
      (by simp [V,LineBundleClass.mk_trivial,nativeRuledTotalMarkedClass]) 0
    rw [← LineBundleClass.mk_trivial,betti_mk]
    exact Module.finrank_zero_of_subsingleton
  have R := ruled_data dim h S F E (mk K) hK gen gram (fun x y w => (rr x y w).1) two
  obtain ⟨L,hL,hClass,hEmpty,_hConv,hEuler,hHigh,hFinite,hEstimate⟩ :=
    hBound x hx w hNefMinus
  let M : ℤ → InvertibleSheaf X := nativeRulingFibreTwistedLine k f L
  have hOne (y : ℤ) (hy : ⌊Yplus⌋+1 ≤ y) : Subsingleton (Cohomology (M y).obj 1) := by
    obtain ⟨_hAdj,hNef,hPos⟩ := hUpper x hx w hNefPlus y hy (M y) (hClass y)
    let D := (M y).tensorProduct K.dual
    have eq : mk (M y) = mk K * mk D := by
      rw [show D = (M y).tensorProduct K.dual from rfl,LineBundleClass.mk_tensorProduct,
        ← LineBundleClass.inv_mk,mul_left_comm,mul_inv_cancel,mul_one]
    exact adjoint_real dim R F test (M y) (mk D) eq hNef hPos
  exact ⟨L,hL,hClass,hEmpty,hOne,hEuler,hHigh,hFinite,hEstimate hOne⟩

/-! Keep the exact original statements available on the manuscript field. -/

theorem actual_original_ruled_arbitrary_section_endpoint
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
                  (W+p)/2-A/(2*((x:ℝ)+2))) := by
  exact BiranII.V094NativeRuledEndpoint.actual_original_ruled_arbitrary_section_endpoint_any_characteristic s hs hSS T

end
end BiranII.V094NativeRuledEndpoint
