import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import Mathlib.RingTheory.Ideal.Operations

/-! Finite pairwise disjoint closed ideals commute with inverse image because
their intersection is their product.  No flatness and no preservation of
arbitrary meets is asserted. -/
namespace BiranII.SecondCenterDisjointIdealBaseChange
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

theorem disjoint_supported_ideal_iInf_eq_product
    {X : Scheme.{u}} {ν : Type w} [Fintype ν] (K : ν → X.IdealSheafData)
    (hd : Pairwise fun a b => Disjoint ((K a).support : Set ↥X) ((K b).support : Set ↥X)) :
    (⨅ a, K a) = ∏ a, K a := by
  classical
  ext U : 2
  let evalU : X.IdealSheafData →* Ideal Γ(X, U.val) :=
    { toFun J := J.ideal U
      map_one' := by simp
      map_mul' _ _ := rfl }
  have hEval (J : X.IdealSheafData) : evalU J = J.ideal U := rfl
  have hInf : (⨅ a, K a).ideal U = ⨅ a, (K a).ideal U := by
    simpa only [iInf_apply] using
      congrArg (fun f : (V : X.affineOpens) → Ideal Γ(X, V.val) => f U)
        (Scheme.IdealSheafData.ideal_iInf K)
  have hc : (↑(Finset.univ : Finset ν) : Set ν).Pairwise
      (Function.onFun IsCoprime (fun a => (K a).ideal U)) := by
    intro a _ b _ hab
    have hTop : K a ⊔ K b = ⊤ := by
      refine (Scheme.IdealSheafData.support_eq_bot_iff (K a ⊔ K b)).mp ?_
      rw [Scheme.IdealSheafData.support_sup]
      apply SetLike.coe_injective
      exact Set.disjoint_iff_inter_eq_empty.mp (hd hab)
    apply Ideal.isCoprime_iff_sup_eq.mpr
    exact congrArg (fun J : X.IdealSheafData => J.ideal U) hTop
  rw [hInf]
  have hp : (∏ a, K a).ideal U = ∏ a, (K a).ideal U :=
    by simpa only [hEval] using (map_prod evalU K Finset.univ)
  rw [hp]
  simpa only [Finset.mem_univ, iInf_pos] using
    (Ideal.prod_eq_iInf_of_pairwise_isCoprime hc).symm

theorem disjoint_supported_ideal_iInf_comap
    {X Y : Scheme.{u}} {ν : Type w} [Finite ν] (K : ν → X.IdealSheafData) (f : Y ⟶ X)
    (hd : Pairwise fun a b => Disjoint ((K a).support : Set ↥X) ((K b).support : Set ↥X)) :
    (⨅ a, K a : X.IdealSheafData).comap f = ⨅ a, (K a).comap f := by
  classical
  let _ : Fintype ν := Fintype.ofFinite ν
  have hpull : Pairwise fun a b =>
      Disjoint (((K a).comap f).support : Set ↥Y) (((K b).comap f).support : Set ↥Y) := by
    intro a b hab
    rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
    exact Set.disjoint_left.mpr (fun x hx hy => Set.disjoint_left.mp (hd hab) hx hy)
  calc
    (⨅ a, K a : X.IdealSheafData).comap f = (∏ a, K a).comap f :=
      congrArg (fun J : X.IdealSheafData => J.comap f)
        (disjoint_supported_ideal_iInf_eq_product K hd)
    _ = ∏ a, (K a).comap f := Scheme.IdealSheafData.comap_prod Finset.univ K f
    _ = ⨅ a, (K a).comap f :=
      (disjoint_supported_ideal_iInf_eq_product (fun a => (K a).comap f) hpull).symm

end
end BiranII.SecondCenterDisjointIdealBaseChange
