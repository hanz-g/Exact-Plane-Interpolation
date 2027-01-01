import BiranIINativeRuledFibreNef
import BiranIINativeRuledRealIntersection
import BiranIIRuledEndpointEstimate

/-! Original Lemma 10.4 upper endpoint numerical adjoint class on the
actual marked ruled tower. This deliberately distinguishes the printed
canonical coordinate expression in the native Picard group from a
proof of its equality with the actual canonical determinant line.
Nefness and positive Chow self-intersection are native conclusions.
No Kawamata--Viehweg vanishing is assumed or asserted here. -/
namespace BiranII.NativeRuledUpperAdjointCoordinates
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeRuledMarkedTower
open BiranII.NativeRuledTotalTransformEuler BiranII.NativeRuledTotalIntersection
open BiranII.NativeRuledRealIntersection BiranII.NativeRuledFibreNef
open BiranII.RuledEndpointEstimate
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u

def nativeRuledCanonicalCoordinateClass {X : Scheme.{u}} {r : ℕ}
    (h : ℕ) (S F : LineBundleClass X) (E : Fin r → LineBundleClass X) : LineBundleClass X :=
    S^(-2:ℤ) * F^(-((h:ℤ)+2)) * ∏ i,E i

theorem actual_native_ruled_adjoint_coordinate_class
    {X : Scheme.{u}} {r : ℕ} (h : ℕ) (S F : LineBundleClass X)
    (E : Fin r → LineBundleClass X) (x y : ℤ) (w : Fin r → ℕ) :
    nativeRuledTotalMarkedClass S F E x y w * (nativeRuledCanonicalCoordinateClass h S F E)⁻¹ =
      nativeRuledTotalMarkedClass S F E (x+2) (y+(h:ℤ)+2) (fun i => w i+1) := by
  classical
  have hK : (nativeRuledCanonicalCoordinateClass h S F E)⁻¹ =
      S^(2:ℤ) * F^((h:ℤ)+2) * ∏ i,E i ^(-1:ℤ) := by
    unfold nativeRuledCanonicalCoordinateClass
    simp only [mul_inv_rev, ←zpow_neg, neg_neg, ←Finset.prod_inv_distrib,zpow_neg_one]
    ac_rfl
  rw [hK]
  unfold nativeRuledTotalMarkedClass
  have hNeg (i : Fin r) : -((w i+1:ℕ):ℤ) = -(w i:ℤ)+(-1:ℤ) := by
    push_cast
    ring
  simp only [hNeg,zpow_add,Finset.prod_mul_distrib]
  ac_rfl

theorem actual_native_ruled_realification
    {X : Scheme.{u}} {r : ℕ} (S F : LineBundleClass X)
    (E : Fin r → LineBundleClass X) (x y : ℤ) (w : Fin r → ℕ) :
    nativeRuledRealClass S F E (x:ℝ) (y:ℝ) (fun i => (w i:ℝ)) =
      (1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (nativeRuledTotalMarkedClass S F E x y w) := by
  classical
  have hT (z : ℤ) (D : LineBundleClass X) :
      (1:ℝ) ⊗ₜ[ℤ] (z • Additive.ofMul D) = (z:ℝ) ⊗ₜ[ℤ] Additive.ofMul D := by
    rw [←TensorProduct.smul_tmul z (1:ℝ) (Additive.ofMul D)]
    simp only [zsmul_eq_mul,mul_one]
  simp only [nativeRuledRealClass,nativeRuledTotalMarkedClass,ofMul_mul,ofMul_prod,
    ofMul_zpow,TensorProduct.tmul_add,TensorProduct.tmul_sum,hT,Int.cast_neg,Int.cast_natCast]

theorem actual_native_ruled_upper_adjoint_coordinates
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
        let Yplus := ruledUpper (x:ℝ) (h:ℝ) A W p
        let N := nativeRuledRealClass S F E ((x:ℝ)+2) (Yplus+(h:ℝ)+2) (fun i => (w i:ℝ)+1)
        (∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm k hdim).baseChange ℝ N
          ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) →
        ∀ y : ℤ, ⌊Yplus⌋+1 ≤ y →
        let C := nativeRuledTotalMarkedClass S F E ((x:ℤ)+2) (y+(h:ℤ)+2) (fun i => w i+1)
        let V := (1:ℝ) ⊗ₜ[ℤ] Additive.ofMul C
        C = nativeRuledTotalMarkedClass S F E (x:ℤ) y w *
          (nativeRuledCanonicalCoordinateClass h S F E)⁻¹ ∧
        (∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm k hdim).baseChange ℝ V
          ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) ∧
        (classIntersectionForm k hdim).baseChange ℝ V V = 2*((x:ℝ)+2)*((y:ℝ)-Yplus) ∧
        0 < classIntersectionNumber k X C C ∧
        0 < (classIntersectionForm k hdim).baseChange ℝ V V := by
  classical
  intro ov
  let _ : X.Over (Spec (.of k)) := ov
  obtain ⟨hInt,hNoeth,hProj,hFact,hdim,hFnef⟩ :=
    actual_native_ruled_total_fibre_nef s hs hRoster hPrior hDom
  refine ⟨hInt,hNoeth,hProj,hFact,hdim,?_⟩
  intro intX noethX projX factX x hx w A W p Yplus N hNef y hy C V
  let _ : IsIntegral X := intX
  let _ : AlgebraicGeometry.IsNoetherian X := noethX
  let _ : X.IsProjectiveOver k := projX
  let _ : ∀ z : X, UniqueFactorizationMonoid (X.presheaf.stalk z) := factX
  let B := (classIntersectionForm k hdim).baseChange ℝ
  let Q : ℝ ⊗[ℤ] Additive (LineBundleClass X) := (1:ℝ) ⊗ₜ[ℤ] Additive.ofMul F
  let N' := nativeRuledRealClass S F E ((x:ℝ)+2) ((y:ℝ)+(h:ℝ)+2) (fun i => (w i:ℝ)+1)
  have hRead : V = N' := by
    dsimp only [V,C,N']
    symm
    simpa only [Int.cast_add,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_one] using
      actual_native_ruled_realification S F E ((x:ℤ)+2) (y+(h:ℤ)+2) (fun i => w i+1)
  have hShift : N' = N + ((y:ℝ)-Yplus) • Q := by
    have hF : (((y:ℝ)+(h:ℝ)+2) ⊗ₜ[ℤ] Additive.ofMul F) =
        ((Yplus+(h:ℝ)+2) ⊗ₜ[ℤ] Additive.ofMul F) +
          (((y:ℝ)-Yplus) ⊗ₜ[ℤ] Additive.ofMul F) := by
      rw [←TensorProduct.add_tmul]
      congr 1
      ring
    dsimp only [N',N,Q,nativeRuledRealClass]
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one,hF]
    ac_rfl
  have hY : Yplus < (y:ℝ) := Int.floor_lt.mp (by omega)
  have hxR : (0:ℝ)<(x:ℝ) := by exact_mod_cast hx
  have hNefV (η : CodimensionOnePoint X) : 0 ≤ B V
      ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η)) := by
    let Z : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
      (1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η)
    let g := B.flip Z
    have hN : 0 ≤ g N := hNef η
    have hQ : 0 ≤ g Q := (hFnef η).2
    change 0 ≤ g V
    rw [hRead,hShift,map_add,map_smul]
    exact add_nonneg hN (smul_nonneg (sub_nonneg.mpr hY.le) hQ)
  let v : Fin r → ℕ := fun i => w i+1
  have hCost : ((∑ j,(v j:ℤ)*(v j:ℤ) : ℤ):ℝ) = A+2*W+p := by
    dsimp only [v,A,W,p]
    push_cast
    calc
      (∑ j,((w j:ℝ)+1)*((w j:ℝ)+1)) =
          ∑ j,((w j:ℝ)^2+2*(w j:ℝ)+1) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
        simp
  have hI := actual_native_ruled_total_intersection π S F E hPrior
    ((x:ℤ)+2) (y+(h:ℤ)+2) ((x:ℤ)+2) (y+(h:ℤ)+2) v v
  change classIntersectionNumber k X C C =
    -(h:ℤ)*((x:ℤ)+2)*((x:ℤ)+2) + ((x:ℤ)+2)*(y+(h:ℤ)+2) +
      ((x:ℤ)+2)*(y+(h:ℤ)+2) - ∑ j,(v j:ℤ)*(v j:ℤ) at hI
  have hIReal := congrArg (fun z : ℤ => (z:ℝ)) hI
  change (classIntersectionNumber k X C C:ℝ) =
    (((-(h:ℤ)*((x:ℤ)+2)*((x:ℤ)+2) + ((x:ℤ)+2)*(y+(h:ℤ)+2) +
      ((x:ℤ)+2)*(y+(h:ℤ)+2) - ∑ j,(v j:ℤ)*(v j:ℤ)):ℤ):ℝ) at hIReal
  rw [Int.cast_sub,hCost] at hIReal
  push_cast at hIReal
  have hFormula : (classIntersectionNumber k X C C:ℝ) = 2*((x:ℝ)+2)*((y:ℝ)-Yplus) := by
    have hx2 : (x:ℝ)+2 ≠ 0 := by positivity
    rw [hIReal]
    dsimp only [Yplus,ruledUpper]
    field_simp [hx2]
    ring
  have hB : B V V = (classIntersectionNumber k X C C:ℝ) := by
    change (classIntersectionForm k hdim).baseChange ℝ
      ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul C) ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul C) = _
    rw [LinearMap.BilinForm.baseChange_tmul,classIntersectionForm_apply]
    simp [zsmul_eq_mul]
  have hPos : 0 < (classIntersectionNumber k X C C:ℝ) := by
    rw [hFormula]
    exact mul_pos (by positivity) (sub_pos.mpr hY)
  refine ⟨(actual_native_ruled_adjoint_coordinate_class h S F E (x:ℤ) y w).symm,
    hNefV,hB.trans hFormula,?_,?_⟩
  · exact_mod_cast hPos
  · rw [hB]
    exact hPos

end
end BiranII.NativeRuledUpperAdjointCoordinates
