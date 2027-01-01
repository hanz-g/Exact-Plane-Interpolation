import EPINativeScalarIntegralMemberBound
import EPINativeNormalizedFactorCoefficientCount
import BiranIIOriginalMovingFactorFinalBound
import Mathlib.Data.Fintype.EquivFin

/-! The native final moving-member estimate from the actual scalar
absolute factors. The original line A is the same r-th class power
of the descended native line C. Each actual scalar factor has prime
member class for the scalar pullback of C and coefficients in the
complete original basis of C. Counting this exact finite orbit and
using one actual integral Cartier member gives the bound, without
assuming C effective or assuming the bound for C. -/
namespace EPI.NativeMovingFactorMemberBound
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
private abbrev B (k : Type u) [Field k] := MvPolynomial (Fin 2) k

theorem actual_native_moving_factor_member_bound
    {k E L : Type u} [Field k] [Field E] [Field L] [IsAlgClosed L]
    [Algebra k L] [Algebra E L]
    {X Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    [Y.Over (Spec (CommRingCat.of L))] [X.IsProjectiveOver k] [Y.IsProjectiveOver L]
    [IsIntegral X] [IsIntegral Y]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]
    (g : Y ⟶ X)
    (H : IsPullback g (Y ↘ Spec (CommRingCat.of L)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (hdimX : topologicalKrullDim X ≤ 2) (hdimY : topologicalKrullDim Y ≤ 2)
    (A C : InvertibleSheaf X) {n : ℕ}
    (hDim : Module.finrank k Γ(A.obj,⊤) = n+1)
    (p : Fin (n+1) → B k) (hp : LinearIndependent k p)
    (t : Fin n → L) (ht : AlgebraicIndependent k t)
    (c : Fin (Module.finrank k Γ(C.obj,⊤)) → B k)
    (S : Finset (B E)) (hS : S.Nonempty)
    (hAbs : ∀ q ∈ S, Irreducible (MvPolynomial.map (algebraMap E L) q))
    (hProd : Associated
      (MvPolynomial.map (algebraMap k L) (p 0) + ∑ i : Fin n,
        MvPolynomial.C (t i) * MvPolynomial.map (algebraMap k L) (p i.succ))
      (∏ q ∈ S, MvPolynomial.map (algebraMap E L) q))
    (hPower : Additive.ofMul (mk A) = (S.card : ℤ) • Additive.ofMul (mk C))
    (hSquare : 0 ≤ classIntersectionNumber k X (mk A) (mk A))
    (hLinear : eulerCharLinearForm k hdimX (Additive.ofMul (mk A)) < 0) :
    letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (CommRingCat.of L))
    ∀ (_hFactors : ∀ q ∈ S, ∃ z : CodimensionOnePoint Y,
      LineBundleClass.pullback g (mk C) = primeDivisorClass z ∧
      ∃ d : Fin (Module.finrank k Γ(C.obj,⊤)) → L, MvPolynomial.map (algebraMap E L) q =
        ∑ i, d i • MvPolynomial.map (algebraMap k L) (c i)),
    (Module.finrank k Γ(A.obj,⊤) : ℝ) ≤ 1 + max
      (Real.sqrt (classIntersectionNumber k X (mk A) (mk A) : ℝ) +
        (classIntersectionNumber k X (mk A) (mk A) : ℝ)/2)
      (-(eulerCharLinearForm k hdimX (Additive.ofMul (mk A)) : ℝ)/2) := by
  classical
  intro hFactors
  let _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (CommRingCat.of L))
  let r : ℕ := S.card
  let b := Module.finrank k Γ(C.obj,⊤)
  let Bsq : ℤ := classIntersectionNumber k X (mk C) (mk C)
  let KB : ℤ := -eulerCharLinearForm k hdimX (Additive.ofMul (mk C))
  have hr : 0 < r := Finset.card_pos.mpr hS
  have hrz : 0 < (r : ℤ) := by exact_mod_cast hr
  obtain ⟨q,hq⟩ := hS
  obtain ⟨z,hz,d₀,hd₀⟩ := hFactors q hq
  have hNonzero : ∃ i : Fin b, d₀ i ≠ 0 := by
    by_contra! he
    apply (hAbs q hq).ne_zero
    rw [hd₀]
    simp only [he,zero_smul,Finset.sum_const_zero]
  obtain ⟨i,_⟩ := hNonzero
  have hb : 0 < b := (Nat.zero_le i.val).trans_lt i.isLt
  let m := b-1
  have hm : m+1 = b := by dsimp [m]; omega
  let ε : Fin (m+1) ≃ Fin b := finCongr hm
  let τ : (↥S) ≃ Fin r := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let c' : Fin (m+1) → B k := c ∘ ε
  let q' (j : Fin r) : B L := MvPolynomial.map (algebraMap E L) (τ.symm j).val
  have hEach (j : Fin r) : ∃ a : Fin (m+1) → L,
      q' j = ∑ l, a l • MvPolynomial.map (algebraMap k L) (c' l) := by
    obtain ⟨_,_,d,hd⟩ := hFactors (τ.symm j).val (τ.symm j).property
    refine ⟨d ∘ ε,?_⟩
    change MvPolynomial.map (algebraMap E L) (τ.symm j).val =
      ∑ l, d (ε l) • MvPolynomial.map (algebraMap k L) (c (ε l))
    rw [hd]
    exact (ε.sum_comp (fun l : Fin b => d l • MvPolynomial.map (algebraMap k L) (c l))).symm
  choose a ha using hEach
  have hProd' : ∏ j : Fin r, q' j = ∏ q ∈ S, MvPolynomial.map (algebraMap E L) q := by
    calc
      _ = ∏ v : ↥S, MvPolynomial.map (algebraMap E L) v.val :=
        τ.symm.prod_comp (fun v : ↥S => MvPolynomial.map (algebraMap E L) v.val)
      _ = _ := Finset.prod_coe_sort S _
  have hAssoc : Associated
      (MvPolynomial.map (algebraMap k L) (p 0) + ∑ i : Fin n,
        MvPolynomial.C (t i) * MvPolynomial.map (algebraMap k L) (p i.succ))
      (∏ j : Fin r, q' j) := hProd'.symm ▸ hProd
  have hCount₀ := NativeNormalizedFactorCoefficientCount.actual_native_normalized_factor_coefficient_count
    p hp t ht c' q' (fun j => (hAbs (τ.symm j).val (τ.symm j).property).ne_zero) a ha hAssoc
  have hCount : Module.finrank k Γ(A.obj,⊤) ≤ 1+r*(b-1) := by
    rw [hDim]
    change n ≤ r*(b-1) at hCount₀
    omega
  have hPow : mk A = (mk C) ^ (r : ℤ) := by
    have he := congrArg Additive.toMul hPower
    simpa only [toMul_ofMul,toMul_zsmul] using he
  have hQeq : classIntersectionNumber k X (mk A) (mk A) = (r : ℤ)*(r : ℤ)*Bsq := by
    rw [hPow,classIntersectionNumber_zpow_left k hdimX,classIntersectionNumber_zpow_right k hdimX]
    change (r : ℤ)*((r : ℤ)*Bsq) = (r : ℤ)*(r : ℤ)*Bsq
    ring
  have hB : 0 ≤ Bsq := by
    by_contra! hNeg
    have h := mul_neg_of_pos_of_neg (mul_pos hrz hrz) hNeg
    rw [hQeq] at hSquare
    exact (not_lt_of_ge hSquare) h
  have hLam : eulerCharLinearForm k hdimX (Additive.ofMul (mk A)) =
      (r : ℤ)*eulerCharLinearForm k hdimX (Additive.ofMul (mk C)) := by
    rw [hPower,map_zsmul,smul_eq_mul]
  have hLC : eulerCharLinearForm k hdimX (Additive.ofMul (mk C)) < 0 := by
    by_contra! h
    have he := mul_nonneg hrz.le h
    rw [hLam] at hLinear
    exact (not_lt_of_ge he) hLinear
  have hKB : 0 < KB := neg_pos.mpr hLC
  have hCliff : 2*(b : ℤ) ≤ Bsq+4 :=
    NativeScalarIntegralMemberBound.actual_native_scalar_integral_member_moving_bound
      g H hdimX hdimY C z hz hB hLC.le
  let χB := LineBundleClass.eulerCharBelow k (mk C) 3
  let χO := LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) 3
  have hEuler : 2*χB = 2*χO+Bsq-KB := by
    have he := two_mul_eulerCharBelow k hdimX (mk C)
    change 2*χB = 2*χO+Bsq + eulerCharLinearForm k hdimX (Additive.ofMul (mk C)) at he
    have hNegKB : -KB = eulerCharLinearForm k hdimX (Additive.ofMul (mk C)) := neg_neg _
    rw [← hNegKB] at he
    omega
  have hQreal : (classIntersectionNumber k X (mk A) (mk A) : ℝ) = (r : ℝ)^2*(Bsq : ℝ) := by
    have he := congrArg (fun j : ℤ => (j : ℝ)) hQeq
    simpa only [Int.cast_mul,Int.cast_natCast,pow_two] using he
  have hKreal : -(eulerCharLinearForm k hdimX (Additive.ofMul (mk A)) : ℝ) =
      (r : ℝ)*(KB : ℝ) := by
    have he : -eulerCharLinearForm k hdimX (Additive.ofMul (mk A)) = (r : ℤ)*KB := by
      rw [hLam]
      change -((r : ℤ)*eulerCharLinearForm k hdimX (Additive.ofMul (mk C))) =
        (r : ℤ)*(-eulerCharLinearForm k hdimX (Additive.ofMul (mk C)))
      exact (mul_neg _ _).symm
    exact_mod_cast he
  exact BiranII.OriginalMovingFactorFinalBound.original_moving_factor_final_bound
    r b (Module.finrank k Γ(A.obj,⊤)) Bsq KB χB χO hr hb hB hKB hEuler hCount hCliff _ _ hQreal hKreal

end
end EPI.NativeMovingFactorMemberBound
