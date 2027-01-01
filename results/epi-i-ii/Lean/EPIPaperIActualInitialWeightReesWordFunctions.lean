import EPIPaperIActualInitialWeightNativeWordSections
import TauCeti.RingTheory.GradedAlgebra.DirectSum

/-! Evaluation of the actual native ambient Rees word in the source
structure ring. This public comparison uses the official affine Rees
algebra isomorphism and matches the original numerator of the native
symmetric-to-Rees map. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Limits DirectSum
open EPIPaperI.ActualInitialWeightRees
open scoped AlgebraicGeometry DirectSum
set_option autoImplicit false
noncomputable section
universe u
variable {X : Scheme.{u}}

/-- On the original affine chart, the actual degree-m numerator of a
pure native Rees word is precisely the product of the original
degree-one functions. No choice of basis or new ideal is involved. -/
theorem actual_native_weighted_rees_word_underlying_product
    (K : X.IdealSheafData) (U : X.affineOpens) (m : ℕ)
    (s : Fin m → Γ(K.reesAlgebra.obj.X 1,U.val)) :
    (show Γ(X,U.val) from (K^m).sheafι.app U.val (nativeWeightedReesNumerator K U.val m s)) =
      ∏ i, (show Γ(X,U.val) from (K^1).sheafι.app U.val
        ((eqToHom (congrFun K.reesAlgebra_obj_X 1)).app U.val (s i))) := by
  let R := Γ(X,U.val)
  let A : ℕ → Type u := fun n => Γ(K.reesAlgebra.obj.X n,U.val)
  let w : ⨁ n, A n := nativeReesWord K U.val m s
  let a (n : ℕ) (z : A n) : R :=
    (K^n).sheafι.app U.val ((eqToHom (congrFun K.reesAlgebra_obj_X n)).app U.val z)
  let e : (⨁ n, A n) ≃ₐ[R] _root_.reesAlgebra (K.ideal U) :=
    K.reesAlgebraSectionsEquiv U.property
  let f : (⨁ n, A n) →+* Polynomial R :=
    (Subalgebra.val (_root_.reesAlgebra (K.ideal U))).toRingHom.comp e.toRingHom
  have hf (n : ℕ) (z : A n) : f (DirectSum.of A n z) = Polynomial.monomial n (a n z) := by
    change (e (DirectSum.of A n z) : Polynomial R) = Polynomial.monomial n (a n z)
    exact K.coe_reesAlgebraSectionsEquiv_of U.property n z
  have hp : f w = Polynomial.monomial m (∏ i, a 1 (s i)) := by
    change f (∏ i, DirectSum.of A 1 (s i)) = _
    rw [map_prod]
    simp_rw [hf,← Polynomial.C_mul_X_pow_eq_monomial,pow_one]
    rw [Finset.prod_mul_distrib,← map_prod,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hw : w ∈ K.reesAlgebra.obj.gradedSectionsGrading U.val m := by
    have h := SetLike.prod_mem_graded (K.reesAlgebra.obj.gradedSectionsGrading U.val)
      (fun _ : Fin m => (1 : ℕ)) (fun i => DirectSum.of A 1 (s i))
      (F := Finset.univ) (fun i _ => K.reesAlgebra.obj.of_mem_gradedSectionsGrading 1 (s i))
    have hs : (∑ _ : Fin m, (1 : ℕ)) = m := by simp
    let P : ℕ → Prop := fun n => w ∈ K.reesAlgebra.obj.gradedSectionsGrading U.val n
    have h' : P (∑ _ : Fin m, (1 : ℕ)) := h
    exact Eq.mp (congrArg P hs) h'
  obtain ⟨y,hy⟩ := (DirectSum.mem_summand (R := R) (M := A)).mp hw
  have hwy : w m = y := by
    have h := congrArg (fun z : ⨁ n, A n => z m) hy
    have hsame : (DirectSum.of A m y) m = y := DirectSum.of_eq_same (β := A) m y
    exact h.symm.trans hsame
  have hpoly : f (DirectSum.of A m y) = Polynomial.monomial m (∏ i, a 1 (s i)) :=
    (congrArg f hy).trans hp
  rw [hf] at hpoly
  have hcoef : a m y = ∏ i, a 1 (s i) := by
    have h := congrArg (fun p : Polynomial R => p.coeff m) hpoly
    simpa only [Polynomial.coeff_monomial_same] using h
  change a m (w m) = ∏ i, a 1 (s i)
  rw [hwy]
  exact hcoef

end
end EPIPaperI.ActualInitialWeightIdeals
