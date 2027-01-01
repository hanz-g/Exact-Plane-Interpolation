import BiranIINativeRuledMarkedTower

/-! The true Chow intersection pairing of two classes in the actual
marked ruled tower. The existing strict native Euler polynomial
determines it by the mixed difference of genuine cohomological χ,
not a newly assigned numerical form. -/
namespace BiranII.NativeRuledTotalIntersection
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open BiranII.NativeRuledTotalTransformEuler
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_ruled_total_factorial_dimension
    {k : Type u} [Field k] {h : ℕ} {X : Scheme.{u}}
    (π : X ⟶ Spec (.of k)) {r : ℕ} (S F : LineBundleClass X)
    (E : Fin r → LineBundleClass X) (hPrior : NativeRuledTotalEulerInput k h π S F E) :
    (∀ z : X, UniqueFactorizationMonoid (X.presheaf.stalk z)) ∧
      topologicalKrullDim X = 2 := by
  let _ : X.Over (Spec (.of k)) := ⟨π⟩
  unfold NativeRuledTotalEulerInput at hPrior
  obtain ⟨hInt,_hProper,hSmooth,_hProj,_hEuler⟩ := hPrior
  let _ : IsIntegral X := hInt
  let _ : SmoothOfRelativeDimension 2 π := hSmooth
  let _ : Smooth π := SmoothOfRelativeDimension.smooth 2 π
  refine ⟨?_,topologicalKrullDim_eq_of_smoothOfRelativeDimension π (n := 2)⟩
  intro z
  let _ := isRegularLocalRing_stalk_of_smooth π z
  infer_instance

theorem actual_native_ruled_total_intersection
    {k : Type u} [Field k] {h : ℕ} {X : Scheme.{u}}
    (π : X ⟶ Spec (.of k)) {r : ℕ} (S F : LineBundleClass X)
    (E : Fin r → LineBundleClass X) (hPrior : NativeRuledTotalEulerInput k h π S F E)
    (x y x' y' : ℤ) (w w' : Fin r → ℕ) :
    let _ : X.Over (Spec (.of k)) := ⟨π⟩
    classIntersectionNumber k X (nativeRuledTotalMarkedClass S F E x y w)
      (nativeRuledTotalMarkedClass S F E x' y' w') =
      -(h:ℤ)*x*x' + x*y' + x'*y - ∑ j,(w j:ℤ)*(w' j:ℤ) := by
  classical
  intro overX
  let _ : X.Over (Spec (.of k)) := overX
  obtain ⟨hFact,hDim⟩ := actual_native_ruled_total_factorial_dimension π S F E hPrior
  let _ : ∀ z : X, UniqueFactorizationMonoid (X.presheaf.stalk z) := hFact
  unfold NativeRuledTotalEulerInput at hPrior
  obtain ⟨hInt,hProper,_hSmooth,hProj,hFormula⟩ := hPrior
  let _ : IsIntegral X := hInt
  let _ : IsProper π := hProper
  let _ : X.IsProjectiveOver k := hProj
  let C (a b : ℤ) (v : Fin r → ℕ) : LineBundleClass X :=
    nativeRuledTotalMarkedClass S F E a b v
  let χ (L : LineBundleClass X) : ℤ := LineBundleClass.eulerCharBelow k L 3
  let cost (v : Fin r → ℕ) : ℤ := ∑ j,(v j:ℤ)*((v j:ℤ)+1)
  let vSum : Fin r → ℕ := fun j => w j + w' j
  let dot : ℤ := ∑ j,(w j:ℤ)*(w' j:ℤ)
  have hχ (a b : ℤ) (v : Fin r → ℕ) :
      2*χ (C a b v) = (a+1)*(2*b+2-(h:ℤ)*a)-cost v :=
    (hFormula a b v).1
  have hC0 : C 0 0 (fun _ => 0) = 1 := by
    simp [C,nativeRuledTotalMarkedClass]
  have hCost0 : cost (fun _ => 0) = 0 := by simp [cost]
  have hχ0 : 2*χ 1 = 2 := by
    have h0 := hχ 0 0 (fun _ => 0)
    rw [hC0,hCost0] at h0
    norm_num at h0
    omega
  have hCadd : C (x+x') (y+y') vSum = C x y w * C x' y' w' := by
    change (S^(x+x') * F^(y+y') * ∏ j,E j ^ (-((w j+w' j : ℕ):ℤ))) =
      (S^x * F^y * ∏ j,E j ^ (-(w j:ℤ))) *
      (S^x' * F^y' * ∏ j,E j ^ (-(w' j:ℤ)))
    have hNeg (j : Fin r) : -((w j+w' j : ℕ):ℤ) = -(w j:ℤ) + -(w' j:ℤ) := by
      push_cast
      ring
    simp only [hNeg,zpow_add,Finset.prod_mul_distrib]
    ac_rfl
  have hCost : cost vSum = cost w + cost w' + 2*dot := by
    unfold cost dot vSum
    calc
      _ = ∑ j, ((w j:ℤ)*((w j:ℤ)+1) +
        (w' j:ℤ)*((w' j:ℤ)+1) + 2*((w j:ℤ)*(w' j:ℤ))) := by
        apply Finset.sum_congr rfl
        intro j _
        push_cast
        ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.mul_sum]
  have hPoly : (x+x'+1)*(2*(y+y')+2-(h:ℤ)*(x+x')) =
      (x+1)*(2*y+2-(h:ℤ)*x) + (x'+1)*(2*y'+2-(h:ℤ)*x') - 2 +
      2*(-(h:ℤ)*x*x' + x*y' + x'*y) := by ring
  have hχ1 := hχ x y w
  have hχ2 := hχ x' y' w'
  have hχ12 := hχ (x+x') (y+y') vSum
  rw [hPoly,hCost,hCadd] at hχ12
  have hMul := Chow.eulerCharBelow_mul k hDim.le (C x y w) (C x' y' w')
  change χ (C x y w * C x' y' w') =
    χ (C x y w) + χ (C x' y' w') - χ 1 +
      classIntersectionNumber k X (C x y w) (C x' y' w') at hMul
  change classIntersectionNumber k X (C x y w) (C x' y' w') =
    -(h:ℤ)*x*x' + x*y' + x'*y - dot
  omega

end
end BiranII.NativeRuledTotalIntersection
