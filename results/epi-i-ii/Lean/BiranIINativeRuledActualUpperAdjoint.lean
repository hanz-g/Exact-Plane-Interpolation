import BiranIINativeRuledPrintedRealAdjoint
import BiranIINativeRuledDistinguishedEulerCanonicalTower

/-! Actual original marked ruled tower: translate the printed upper
nef test using the actual canonical line, not a coordinate substitute.
The resulting actual adjoint of every line of class D_y above the
top cutoff is nef and has positive square. This is the exact
geometric input to the missing characteristic-zero KV theorem. -/
namespace BiranII.NativeRuledActualUpperAdjoint
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeRuledMarkedTower
open BiranII.NativeRuledTotalTransformEuler BiranII.NativeRuledRealIntersection
open BiranII.NativeRuledEulerCanonicalStep BiranII.NativeRuledDistinguishedEulerCanonicalTower
open BiranII.NativeRuledUpperAdjointCoordinates BiranII.NativeRuledPrintedRealAdjoint
open BiranII.RuledEndpointEstimate
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_ruled_actual_upper_adjoint
    {k : Type u} [Field k] {h : ℕ}
    (s : projectiveLine k ⟶ nativeHirzebruchSurface k h)
    (hs : s ≫ nativeHirzebruchRuling k h = 𝟙 (projectiveLine k))
    {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {f : X ⟶ projectiveLine k} {r : ℕ}
    {T : NativeRuledTower k h X π f r}
    {S F : LineBundleClass X} {E : Fin r → LineBundleClass X}
    (hRoster : NativeRuledTotalTransformRoster k h s hs T S F E)
    (hPrior : NativeRuledEulerCanonicalInput k h π S F E)
    (hDom : IsDominant f) :
    let _ : X.Over (Spec (.of k)) := ⟨π⟩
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
          let Yplus := ruledUpper (x:ℝ) (h:ℝ) A W p
          let N := nativeRuledRealClass S F E (x:ℝ) Yplus (fun i => (w i:ℝ)) -
            (1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (mk K)
          (∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm k hdim).baseChange ℝ N
            ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) →
          ∀ y : ℤ, ⌊Yplus⌋+1 ≤ y →
          ∀ D : InvertibleSheaf X, mk D = nativeRuledTotalMarkedClass S F E (x:ℤ) y w →
          let C := InvertibleSheaf.tensorProduct D (InvertibleSheaf.dual K)
          let V := (1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (mk C)
          mk C = nativeRuledTotalMarkedClass S F E ((x:ℤ)+2) (y+(h:ℤ)+2) (fun i => w i+1) ∧
          (∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm k hdim).baseChange ℝ V
            ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) ∧
          0 < classIntersectionNumber k X (mk C) (mk C) := by
  classical
  intro ov
  let _ : X.Over (Spec (.of k)) := ov
  obtain ⟨hEuler,sm,hK⟩ := hPrior
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hUpper⟩ :=
    actual_native_ruled_upper_adjoint_coordinates s hs hRoster hEuler hDom
  refine ⟨sm,hInt,hNoeth,hProj,hFact,hdim,?_⟩
  intro intX noethX projX factX K x hx w A W p Yplus N hNef y hy D hD C V
  let _ : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)) := sm
  let _ : IsIntegral X := intX
  let _ : AlgebraicGeometry.IsNoetherian X := noethX
  let _ : X.IsProjectiveOver k := projX
  let _ : ∀ z : X, UniqueFactorizationMonoid (X.presheaf.stalk z) := factX
  have hKC : mk K = nativeRuledCanonicalCoordinateClass h S F E := hK
  let N' := nativeRuledRealClass S F E ((x:ℝ)+2) (Yplus+(h:ℝ)+2) (fun i => (w i:ℝ)+1)
  have hRead : N = N' := by
    change nativeRuledRealClass S F E (x:ℝ) Yplus (fun i => (w i:ℝ)) -
      (1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (mk K) = N'
    rw [hKC]
    exact actual_native_ruled_printed_real_adjoint h S F E x w Yplus
  have hNef' (η : CodimensionOnePoint X) : 0 ≤
      (classIntersectionForm k hdim).baseChange ℝ N'
        ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η)) := by
    rw [←hRead]
    exact hNef η
  obtain ⟨hCoord,hNefC,_hSquare,hPos,_hReal⟩ := hUpper x hx w hNef' y hy
  have hClass : mk C =
      nativeRuledTotalMarkedClass S F E ((x:ℤ)+2) (y+(h:ℤ)+2) (fun i => w i+1) := by
    change mk (InvertibleSheaf.tensorProduct D (InvertibleSheaf.dual K)) = _
    rw [mk_tensorProduct,←inv_mk,hD,hKC]
    exact hCoord.symm
  refine ⟨hClass,?_,?_⟩
  · intro η
    change 0 ≤ (classIntersectionForm k hdim).baseChange ℝ
      ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (mk C))
      ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))
    rw [hClass]
    exact hNefC η
  · rw [hClass]
    exact hPos

end
end BiranII.NativeRuledActualUpperAdjoint
