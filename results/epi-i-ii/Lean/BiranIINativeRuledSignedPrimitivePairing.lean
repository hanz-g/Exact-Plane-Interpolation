import BiranIINativeRuledPrimitiveGram

/-! Exact arbitrary signed integral Picard coordinates on the same
native ruled marked tower. Unlike the earlier natural-weight Euler
formula, no sign condition is imposed on these coordinates. Recover
their intersections directly from the actual primitive Chow Gram. -/
namespace BiranII.NativeRuledSignedPrimitivePairing
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open BiranII.NativeRuledTotalTransformEuler BiranII.NativeRuledTotalIntersection
open BiranII.NativeRuledPrimitiveGram
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_ruled_signed_primitive_pairing
    {k : Type u} [Field k] {h : ℕ} {X : Scheme.{u}}
    (π : X ⟶ Spec (.of k)) {r : ℕ} (S F : LineBundleClass X)
    (E : Fin r → LineBundleClass X) (hPrior : NativeRuledTotalEulerInput k h π S F E)
    (x y : ℤ) (w : Fin r → ℤ) :
    let _ : X.Over (Spec (.of k)) := ⟨π⟩
    let D := S^x * F^y * ∏ i,E i ^ (-w i)
    classIntersectionNumber k X D S = -(h:ℤ)*x+y ∧
    classIntersectionNumber k X D F = x ∧
    (∀ i, classIntersectionNumber k X D (E i) = w i) ∧
    classIntersectionNumber k X D D = 2*x*y-(h:ℤ)*x^2-∑ i,(w i)^2 := by
  classical
  intro ov D
  let _ : X.Over (Spec (.of k)) := ov
  obtain ⟨hFact,hDim⟩ := actual_native_ruled_total_factorial_dimension π S F E hPrior
  obtain ⟨hSS,hSF,hFF,hCross,hDiag⟩ :=
    actual_native_ruled_primitive_gram π S F E hPrior
  unfold NativeRuledTotalEulerInput at hPrior
  obtain ⟨hInt,_hProper,_hSmooth,hProj,_hFormula⟩ := hPrior
  let _ : IsIntegral X := hInt
  let _ : X.IsProjectiveOver k := hProj
  let _ : ∀ z : X, UniqueFactorizationMonoid (X.presheaf.stalk z) := hFact
  let hd : topologicalKrullDim X ≤ 2 := hDim.le
  have hProd (b : LineBundleClass X) (s : Finset (Fin r)) :
      classIntersectionNumber k X (∏ i ∈ s, E i ^ (-w i)) b =
        ∑ i ∈ s, (-w i)*classIntersectionNumber k X (E i) b := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,
        classIntersectionNumber_mul_left k hd,classIntersectionNumber_zpow_left k hd,ih]
  have hDpair (b : LineBundleClass X) : classIntersectionNumber k X D b =
      x*classIntersectionNumber k X S b + y*classIntersectionNumber k X F b +
        ∑ i, (-w i)*classIntersectionNumber k X (E i) b := by
    change classIntersectionNumber k X (S^x * F^y * ∏ i,E i ^ (-w i)) b = _
    rw [classIntersectionNumber_mul_left k hd,classIntersectionNumber_mul_left k hd,
      classIntersectionNumber_zpow_left k hd,classIntersectionNumber_zpow_left k hd,hProd]
  have hFS : classIntersectionNumber k X F S = 1 :=
    (classIntersectionNumber_comm (k := k) F S).trans hSF
  have hES (i : Fin r) : classIntersectionNumber k X (E i) S = 0 :=
    (classIntersectionNumber_comm (k := k) (E i) S).trans (hCross i).1
  have hEF (i : Fin r) : classIntersectionNumber k X (E i) F = 0 :=
    (classIntersectionNumber_comm (k := k) (E i) F).trans (hCross i).2
  have hDS : classIntersectionNumber k X D S = -(h:ℤ)*x+y := by
    rw [hDpair,hSS,hFS]
    simp only [mul_one,hES,mul_zero,Finset.sum_const_zero,add_zero]
    ring
  have hDF : classIntersectionNumber k X D F = x := by
    rw [hDpair,hSF,hFF]
    simp [hEF]
  have hDE (i : Fin r) : classIntersectionNumber k X D (E i) = w i := by
    rw [hDpair,(hCross i).1,(hCross i).2]
    simp only [mul_zero,zero_add]
    rw [Finset.sum_eq_single i]
    · simp [hDiag]
    · intro j _ hne
      simp [hDiag,hne]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hSD : classIntersectionNumber k X S D = -(h:ℤ)*x+y :=
    (classIntersectionNumber_comm (k := k) S D).trans hDS
  have hFD : classIntersectionNumber k X F D = x :=
    (classIntersectionNumber_comm (k := k) F D).trans hDF
  have hED (i : Fin r) : classIntersectionNumber k X (E i) D = w i :=
    (classIntersectionNumber_comm (k := k) (E i) D).trans (hDE i)
  refine ⟨hDS,hDF,hDE,?_⟩
  rw [hDpair,hSD,hFD]
  simp only [hED,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg,pow_two]
  ring

end
end BiranII.NativeRuledSignedPrimitivePairing
