import BiranIINativeRealLineSectionIntersection
import Mathlib.Algebra.Order.Floor.Ring

/-! II Lemma 10.2: rigid native real and integral pairing on a finite
primitive total-transform roster. The supplied Gram equalities are
actual Chow intersections (obtained for the exact arbitrary marked
tower from the native total-transform basis). No geometric model is
replaced by a numerical cone. -/
namespace BiranII.NativeMarkedGramLowerEndpoint
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open BiranII.NativeRealLineSectionIntersection
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [X.IsProjectiveOver k] [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
variable {n : ℕ}

omit [AlgebraicGeometry.IsNoetherian X] in
theorem actual_native_primitive_roster_real_integer_pairing
    (hdim : topologicalKrullDim X ≤ 2)
    (H : LineBundleClass X) (E : Fin n → LineBundleClass X)
    (hSelf : classIntersectionNumber k X H H = 1)
    (hCross : ∀ i, classIntersectionNumber k X H (E i) = 0)
    (hDiag : ∀ i, classIntersectionNumber k X (E i) (E i) = -1)
    (hOther : ∀ i j, i ≠ j → classIntersectionNumber k X (E i) (E j) = 0)
    (r : ℝ) (a : Fin n → ℝ) (d : ℤ) (w : Fin n → ℤ) :
    ((classIntersectionForm k hdim).baseChange ℝ)
      (r ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-(a i)) ⊗ₜ[ℤ] Additive.ofMul (E i))
      ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (H^d * ∏ i, E i ^ (-w i))) =
      r*(d : ℝ) - ∑ i, a i*(w i : ℝ) := by
  classical
  let C : LineBundleClass X := H^d * ∏ i, E i ^ (-w i)
  have hProd (A : LineBundleClass X) (s : Finset (Fin n)) :
      classIntersectionNumber k X A (∏ i ∈ s, E i ^ (-w i)) =
        ∑ i ∈ s, (-w i)*classIntersectionNumber k X A (E i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,
        classIntersectionNumber_mul_right k hdim,classIntersectionNumber_zpow_right k hdim,ih]
  have hPair (A : LineBundleClass X) :
      classIntersectionNumber k X A C =
        d*classIntersectionNumber k X A H +
          ∑ i, (-w i)*classIntersectionNumber k X A (E i) := by
    change classIntersectionNumber k X A (H^d * ∏ i, E i ^ (-w i)) = _
    rw [classIntersectionNumber_mul_right k hdim,classIntersectionNumber_zpow_right k hdim,hProd]
  have hH : classIntersectionNumber k X H C = d := by
    rw [hPair,hSelf]
    simp [hCross]
  have hE (i : Fin n) : classIntersectionNumber k X (E i) C = w i := by
    have hEH : classIntersectionNumber k X (E i) H = 0 :=
      (classIntersectionNumber_comm (k := k) (E i) H).trans (hCross i)
    rw [hPair,hEH,mul_zero,zero_add,Finset.sum_eq_single i]
    · simp [hDiag i]
    · intro j _ hj
      rw [hOther i j (Ne.symm hj),mul_zero]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  let B := (classIntersectionForm k hdim).baseChange ℝ
  let W : ℝ ⊗[ℤ] Additive (LineBundleClass X) := (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul C
  let f := B.flip W
  have hEval (s : ℝ) (A : LineBundleClass X) :
      f (s ⊗ₜ[ℤ] Additive.ofMul A) = s*(classIntersectionNumber k X A C : ℝ) := by
    change ((classIntersectionForm k hdim).baseChange ℝ)
      (s ⊗ₜ[ℤ] Additive.ofMul A)
      ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul C) = _
    rw [LinearMap.BilinForm.baseChange_tmul,classIntersectionForm_apply]
    simp only [mul_one,zsmul_eq_mul]
    exact mul_comm _ _
  change f (r ⊗ₜ[ℤ] Additive.ofMul H +
    ∑ i, (-(a i)) ⊗ₜ[ℤ] Additive.ofMul (E i)) = _
  simp only [map_add,map_sum,hEval,hH,hE,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem actual_native_primitive_roster_lower_endpoint
    (hdim : topologicalKrullDim X ≤ 2)
    (H : LineBundleClass X) (E : Fin n → LineBundleClass X)
    (hSelf : classIntersectionNumber k X H H = 1)
    (hCross : ∀ i, classIntersectionNumber k X H (E i) = 0)
    (hDiag : ∀ i, classIntersectionNumber k X (E i) (E i) = -1)
    (hOther : ∀ i j, i ≠ j → classIntersectionNumber k X (E i) (E j) = 0)
    (a : Fin n → ℕ) (d : ℕ) (L : InvertibleSheaf X)
    (hL : mk L = H^(d : ℤ) * ∏ i, E i ^ (-(a i : ℤ))) :
    let R₀ := Real.sqrt (∑ i, (a i : ℝ)^2)
    let N : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
      R₀ ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-(a i : ℝ)) ⊗ₜ[ℤ] Additive.ofMul (E i)
    ((classIntersectionForm k hdim).baseChange ℝ) N
      ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (mk L)) =
      R₀*(d : ℝ)-R₀^2 ∧
    (0 < R₀ →
      (∀ η : CodimensionOnePoint X, 0 ≤ ((classIntersectionForm k hdim).baseChange ℝ) N
        ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) →
      (d : ℤ) ≤ ⌈R₀⌉-1 →
      Subsingleton Γ(L.obj,⊤) ∧ Module.finrank k Γ(L.obj,⊤) = 0) := by
  classical
  intro R₀ N
  have hSq : R₀^2 = ∑ i, (a i : ℝ)^2 := Real.sq_sqrt (by positivity)
  have hPair := actual_native_primitive_roster_real_integer_pairing k hdim H E hSelf hCross
    hDiag hOther R₀ (fun i => (a i : ℝ)) (d : ℤ) (fun i => (a i : ℤ))
  have hReal : ((classIntersectionForm k hdim).baseChange ℝ) N
      ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (mk L)) =
      R₀*(d : ℝ) - R₀^2 := by
    rw [hL,hSq]
    simpa only [Int.cast_natCast,pow_two] using hPair
  refine ⟨hReal,?_⟩
  intro hR hNef hd
  have hLtZ : (d : ℤ) < ⌈R₀⌉ := by omega
  have hLt : (d : ℝ) < R₀ := by
    simpa only [Int.cast_natCast] using Int.lt_ceil.mp hLtZ
  have hNeg : ((classIntersectionForm k hdim).baseChange ℝ) N
      ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (mk L)) < 0 := by
    rw [hReal,show R₀ * (d : ℝ)-R₀^2 = R₀*((d : ℝ)-R₀) by ring]
    exact mul_neg_of_pos_of_neg hR (sub_neg.mpr hLt)
  have hEmpty : Subsingleton Γ(L.obj,⊤) :=
    actual_native_real_negative_line_intersection_no_sections k hdim N L hNef hNeg
  let _ : Subsingleton Γ(L.obj,⊤) := hEmpty
  exact ⟨hEmpty,Module.finrank_zero_of_subsingleton⟩

end
end BiranII.NativeMarkedGramLowerEndpoint
