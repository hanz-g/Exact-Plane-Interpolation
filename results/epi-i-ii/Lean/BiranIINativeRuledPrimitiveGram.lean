import BiranIINativeRuledTotalIntersection

/-! Primitive section/fibre/exceptional pairings in the exact native
total-transform roster, recovered from the genuine Chow mixed Euler
calculation. The positive E_i is the inverse of the marked Cartier
ideal class carried by the tower, so all signs are explicit. -/
namespace BiranII.NativeRuledPrimitiveGram
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open BiranII.NativeRuledTotalTransformEuler BiranII.NativeRuledTotalIntersection
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

def nativeRuledUnitWeight {r : ℕ} (i j : Fin r) : ℕ := if j=i then 1 else 0

theorem actual_native_ruled_primitive_class_readback {X : Scheme.{u}} {r : ℕ}
    (S F : LineBundleClass X) (E : Fin r → LineBundleClass X) :
    nativeRuledTotalMarkedClass S F E 1 0 (fun _ => 0) = S ∧
    nativeRuledTotalMarkedClass S F E 0 1 (fun _ => 0) = F ∧
    ∀ i, nativeRuledTotalMarkedClass S F E 0 0 (nativeRuledUnitWeight i) = (E i)⁻¹ := by
  classical
  refine ⟨by simp [nativeRuledTotalMarkedClass],by simp [nativeRuledTotalMarkedClass],?_⟩
  intro i
  unfold nativeRuledTotalMarkedClass
  simp only [zpow_zero,one_mul]
  rw [Finset.prod_eq_single i]
  · simp [nativeRuledUnitWeight]
  · intro j _ hne
    simp [nativeRuledUnitWeight,hne]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem actual_native_ruled_basis_pairing
    {k : Type u} [Field k] {h : ℕ} {X : Scheme.{u}}
    (π : X ⟶ Spec (.of k)) {r : ℕ} (S F : LineBundleClass X)
    (E : Fin r → LineBundleClass X) (hPrior : NativeRuledTotalEulerInput k h π S F E)
    (x y : ℤ) (w : Fin r → ℕ) :
    let _ : X.Over (Spec (.of k)) := ⟨π⟩
    let D := nativeRuledTotalMarkedClass S F E x y w
    classIntersectionNumber k X S D = -(h:ℤ)*x+y ∧
    classIntersectionNumber k X F D = x ∧
    ∀ i, classIntersectionNumber k X (E i)⁻¹ D = -(w i:ℤ) := by
  classical
  intro ov D
  let _ : X.Over (Spec (.of k)) := ov
  obtain ⟨hS,hF,hE⟩ := actual_native_ruled_primitive_class_readback S F E
  have hPair (a b : ℤ) (v : Fin r → ℕ) :
      classIntersectionNumber k X (nativeRuledTotalMarkedClass S F E a b v) D =
      -(h:ℤ)*a*x + a*y + x*b - ∑ j,(v j:ℤ)*(w j:ℤ) :=
    actual_native_ruled_total_intersection π S F E hPrior a b x y v w
  refine ⟨?_,?_,?_⟩
  · have h := hPair 1 0 (fun _ => 0)
    rw [hS] at h
    simpa using h
  · have h := hPair 0 1 (fun _ => 0)
    rw [hF] at h
    simpa using h
  · intro i
    have h := hPair 0 0 (nativeRuledUnitWeight i)
    rw [hE i] at h
    have hDot : (∑ j, (nativeRuledUnitWeight i j:ℤ)*(w j:ℤ)) = (w i:ℤ) := by
      rw [Finset.sum_eq_single i]
      · simp [nativeRuledUnitWeight]
      · intro j _ hne
        simp [nativeRuledUnitWeight,hne]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    rw [hDot] at h
    simpa using h

theorem actual_native_ruled_primitive_gram
    {k : Type u} [Field k] {h : ℕ} {X : Scheme.{u}}
    (π : X ⟶ Spec (.of k)) {r : ℕ} (S F : LineBundleClass X)
    (E : Fin r → LineBundleClass X) (hPrior : NativeRuledTotalEulerInput k h π S F E) :
    let _ : X.Over (Spec (.of k)) := ⟨π⟩
    classIntersectionNumber k X S S = -(h:ℤ) ∧
      classIntersectionNumber k X S F = 1 ∧ classIntersectionNumber k X F F = 0 ∧
      (∀ i, classIntersectionNumber k X S (E i) = 0 ∧
        classIntersectionNumber k X F (E i) = 0) ∧
      (∀ i j, classIntersectionNumber k X (E i) (E j) = if i=j then -1 else 0) := by
  classical
  intro ov
  let _ : X.Over (Spec (.of k)) := ov
  obtain ⟨hFact,hDim⟩ := actual_native_ruled_total_factorial_dimension π S F E hPrior
  let _ : ∀ z : X, UniqueFactorizationMonoid (X.presheaf.stalk z) := hFact
  have hGeo := hPrior
  unfold NativeRuledTotalEulerInput at hGeo
  obtain ⟨hInt,_hProper,_hSmooth,hProj,_hFormula⟩ := hGeo
  let _ : IsIntegral X := hInt
  let _ : X.IsProjectiveOver k := hProj
  obtain ⟨hS,hF,hE⟩ := actual_native_ruled_primitive_class_readback S F E
  have hS0 := actual_native_ruled_basis_pairing π S F E hPrior 1 0 (fun _ => 0)
  have hF0 := actual_native_ruled_basis_pairing π S F E hPrior 0 1 (fun _ => 0)
  have hSS : classIntersectionNumber k X S S = -(h:ℤ) := by
    rw [hS] at hS0
    simpa using hS0.1
  have hSF : classIntersectionNumber k X S F = 1 := by
    rw [hF] at hF0
    simpa using hF0.1
  have hFF : classIntersectionNumber k X F F = 0 := by
    rw [hF] at hF0
    exact hF0.2.1
  refine ⟨hSS,hSF,hFF,?_,?_⟩
  · intro i
    have hE0 := actual_native_ruled_basis_pairing π S F E hPrior 0 0 (nativeRuledUnitWeight i)
    rw [hE i] at hE0
    have hES := hE0.1
    have hEF := hE0.2.1
    rw [classIntersectionNumber_inv_right k hDim.le] at hES hEF
    exact ⟨by omega,by omega⟩
  · intro i j
    have hE0 := actual_native_ruled_basis_pairing π S F E hPrior 0 0 (nativeRuledUnitWeight j)
    rw [hE j] at hE0
    have hi := hE0.2.2 i
    rw [classIntersectionNumber_inv_inv k hDim.le] at hi
    by_cases hij : i=j
    · subst j
      simpa [nativeRuledUnitWeight] using hi
    · simpa [nativeRuledUnitWeight,hij] using hi

end
end BiranII.NativeRuledPrimitiveGram
