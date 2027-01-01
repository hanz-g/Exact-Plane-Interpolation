import BiranIIActualOriginalFiniteMarkedTowerTotalTransforms
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-! II, Proposition 4.3: exact integral total-transform coordinates and
the actual native RR polynomial on the fixed original blowup. The
previous actual tower supplies geometry, generators and primitive Chow
matrix; the resulting coordinates are bijective. Real Euler
coefficients will be the casts of these actual integer invariants. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_original_total_transform_pairing_rr
    {k : Type u} [Field k] {X : Scheme.{u}}
    (π : X ⟶ Spec (.of k)) {n : ℕ}
    (H : LineBundleClass X) (E : Fin n → LineBundleClass X)
    (hBasis : OriginalTotalTransformBasisInput k π n H E) :
    let _ : X.Over (Spec (.of k)) := ⟨π⟩
    let D (d : ℤ) (w : Fin n → ℤ) := H^d * ∏ i, E i ^ (-w i)
    let χ (a : LineBundleClass X) := LineBundleClass.eulerCharBelow k a 3
    let linear (a : LineBundleClass X) := χ a - χ a⁻¹
    Function.Bijective (fun z : ℤ × (Fin n → ℤ) => D z.1 z.2) ∧
      (∀ (d d' : ℤ) (w w' : Fin n → ℤ),
        classIntersectionNumber k X (D d w) (D d' w') =
          d*d' - ∑ i, w i*w' i) ∧
      (∀ (d : ℤ) (w : Fin n → ℤ),
        2*χ (D d w) = 2*χ 1 + (d*d - ∑ i, w i*w i) +
          (d*linear H - ∑ i, w i*linear (E i))) := by
  classical
  intro overX D χ linear
  let _ : X.Over (Spec (.of k)) := overX
  unfold OriginalTotalTransformBasisInput at hBasis
  obtain ⟨hInt,hProper,hSmooth,hProj,hGen,hSelf,hCross,hDiag,hOther,_hTwo⟩ := hBasis
  let _ : IsIntegral X := hInt
  let _ : IsProper π := hProper
  let _ : SmoothOfRelativeDimension 2 π := hSmooth
  let _ : Smooth π := SmoothOfRelativeDimension.smooth 2 π
  let _ : X.IsProjectiveOver k := hProj
  have hFact (x : X) : UniqueFactorizationMonoid (X.presheaf.stalk x) := by
    let _ := isRegularLocalRing_stalk_of_smooth π x
    infer_instance
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
  have hDim : topologicalKrullDim X ≤ 2 :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension π (n := 2)).le
  have hProd (w : Fin n → ℤ) (b : LineBundleClass X) (s : Finset (Fin n)) :
      classIntersectionNumber k X (∏ i ∈ s, E i ^ (-w i)) b =
        ∑ i ∈ s, (-w i)*classIntersectionNumber k X (E i) b := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,
        classIntersectionNumber_mul_left k hDim,classIntersectionNumber_zpow_left k hDim,ih]
  have hDpair (d : ℤ) (w : Fin n → ℤ) (b : LineBundleClass X) :
      classIntersectionNumber k X (D d w) b =
        d*classIntersectionNumber k X H b +
          ∑ i, (-w i)*classIntersectionNumber k X (E i) b := by
    change classIntersectionNumber k X (H^d * ∏ i, E i ^ (-w i)) b = _
    rw [classIntersectionNumber_mul_left k hDim,classIntersectionNumber_zpow_left k hDim,hProd]
  have hEH (i : Fin n) : classIntersectionNumber k X (E i) H = 0 :=
    (classIntersectionNumber_comm (k := k) (E i) H).trans (hCross i)
  have hDH (d : ℤ) (w : Fin n → ℤ) : classIntersectionNumber k X (D d w) H = d := by
    rw [hDpair,hSelf]
    simp [hEH]
  have hDE (d : ℤ) (w : Fin n → ℤ) (i : Fin n) :
      classIntersectionNumber k X (D d w) (E i) = w i := by
    rw [hDpair,hCross i,mul_zero,zero_add,Finset.sum_eq_single i]
    · simp [hDiag i]
    · intro j _ hne
      rw [hOther j i hne,mul_zero]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hHD (d : ℤ) (w : Fin n → ℤ) : classIntersectionNumber k X H (D d w) = d :=
    (classIntersectionNumber_comm (k := k) H (D d w)).trans (hDH d w)
  have hED (d : ℤ) (w : Fin n → ℤ) (i : Fin n) :
      classIntersectionNumber k X (E i) (D d w) = w i :=
    (classIntersectionNumber_comm (k := k) (E i) (D d w)).trans (hDE d w i)
  have hPair (d d' : ℤ) (w w' : Fin n → ℤ) :
      classIntersectionNumber k X (D d w) (D d' w') =
        d*d' - ∑ i, w i*w' i := by
    rw [hDpair,hHD]
    simp only [hED,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]
  let f := eulerCharLinearForm k hDim
  have hf (a : LineBundleClass X) : f (Additive.ofMul a) = linear a := rfl
  have hLin (d : ℤ) (w : Fin n → ℤ) :
      f (Additive.ofMul (D d w)) = d*linear H - ∑ i, w i*linear (E i) := by
    change f (Additive.ofMul (H^d * ∏ i, E i ^ (-w i))) = _
    simp only [ofMul_mul,ofMul_zpow,ofMul_prod,map_add,
      map_sum,map_zsmul,smul_eq_mul,hf,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]
  refine ⟨⟨?_,?_⟩,hPair,?_⟩
  · rintro ⟨d,w⟩ ⟨d',w'⟩ h
    change D d w = D d' w' at h
    have hd := congrArg (fun a : LineBundleClass X => classIntersectionNumber k X a H) h
    rw [hDH,hDH] at hd
    have hw (i : Fin n) : w i = w' i := by
      have hwi := congrArg (fun a : LineBundleClass X => classIntersectionNumber k X a (E i)) h
      rw [hDE,hDE] at hwi
      exact hwi
    exact Prod.ext hd (funext hw)
  · intro a
    obtain ⟨d,w,ha⟩ := hGen a
    exact ⟨(d,w),ha.symm⟩
  · intro d w
    have h := two_mul_eulerCharBelow k hDim (D d w)
    change 2*χ (D d w) = 2*χ 1 +
      classIntersectionNumber k X (D d w) (D d w) + f (Additive.ofMul (D d w)) at h
    rw [hPair,hLin] at h
    exact h

end
end BiranII.JointOrdinary
