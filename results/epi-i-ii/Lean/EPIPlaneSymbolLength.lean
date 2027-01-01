import EPIPlaneSymbolTests
import EPI.AdjointOrdinary

/-! The length of each plane row block is the difference of two
triangular numbers. This reuses the residual length formula. -/
namespace EPI.Incidence.Coble.TwoWeights.CentralJets
noncomputable section
set_option autoImplicit false
open EPIOneMarkedRees EPI.PolynomialJet Image Bridge Smoothing Seam
open BiranII Module EPIShared.ActualAtSitesMatrix MarkedSlice
universe u
variable {K : Type u} [Field K] {m n : ℕ}
  {v : Ten → K × K} {A : Div} {f : Bin K} {p : K × K}
attribute [local instance 2100] Field.toCommRing

abbrev PlanePart (f : Bin K) (p : K × K) (n : ℕ) :=
  Coord f ⧸ jetIdeal f p n

def parts (f : Bin K) (p : K × K) (n : ℕ) :
    PlanePart f p n ≃ₗ[K] (Bin K ⧸ (ideal f ⊔ markedIdeal p ^ n)) :=
  (DoubleQuot.quotQuotEquivQuotSupₐ K (ideal f) (markedIdeal p ^ n)).toLinearEquiv

instance finite_part (f : Bin K) (p : K × K) (n : ℕ) : Module.Finite K (PlanePart f p n) := by
  let _ := EPI.Adjoint.finite_power p n
  let _ : Module.Finite K (Bin K ⧸ (ideal f ⊔ markedIdeal p ^ n)) :=
    EPI.Adjoint.cofinite (show markedIdeal p ^ n ≤ ideal f ⊔ markedIdeal p ^ n from le_sup_right)
  exact Module.Finite.equiv (parts f p n).symm

theorem part_length (h : ExactOrder p f m) (n : ℕ) :
    finrank K (PlanePart f p n) + tri (n-m) = tri n := by
  have a : EPI.Adjoint.Exact 0 m (EPI.PolynomialJet.shift p f) :=
    ⟨(EPI.Adjoint.ordinary _ _ _).mpr h.1,mt (EPI.Adjoint.ordinary _ _ _).mp h.2⟩
  rw [(parts f p n).finrank_eq,sup_comm]
  exact EPI.Adjoint.ordinary_length a n

def lengthAt (m n : ℕ) := tri n - tri (n-m)

abbrev Blocks (v : Ten → K × K) (f : Bin K) (A D : Div) (m : ℕ) :=
  (l : Ten) → (j : Fin m) → PlanePart f (v l) (depth A D l j)

def planeRows (v : Ten → K × K) (f : Bin K) (D : Div) (z : TestRow A → K) (m : ℕ) :
    (Fin (m+1) → Coord f) →ₗ[K] Blocks v f A D m :=
  LinearMap.pi fun l => LinearMap.pi fun j =>
    (Ideal.Quotient.mkₐ K (jetIdeal f (v l) (depth A D l j))).toLinearMap.comp
      ((LinearMap.proj j.castSucc).comp (translateAt v f z l m))

theorem blocks_size (U : Actual v A f) (D : Div) (m : ℕ) :
    finrank K (Blocks v f A D m) =
      ∑ l, ∑ j : Fin m, lengthAt (ordersOf A l) (depth A D l j) := by
  let fr (V : Type u) [AddCommGroup V] [h : Module K V] : Module.Free K V :=
    Module.Free.of_divisionRing K V
  let _ : ∀ (l : Ten) (j : Fin m), Module.Free K (PlanePart f (v l) (depth A D l j)) :=
    fun l j => @fr (PlanePart f (v l) (depth A D l j)) _ (inferInstanceAs (Module K (PlanePart f (v l) (depth A D l j))))
  let _ : ∀ l : Ten, Module.Free K ((j : Fin m) → PlanePart f (v l) (depth A D l j)) :=
    fun l => @fr ((j : Fin m) → PlanePart f (v l) (depth A D l j)) _ (inferInstanceAs (Module K ((j : Fin m) → PlanePart f (v l) (depth A D l j))))
  unfold Blocks
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold lengthAt
  have e := part_length (U.order l) (depth A D l j)
  omega

theorem collapse (m n a : ℕ) :
    (∑ j : Fin a, lengthAt m (n-m*j.val)) + tri (n-m*a) = tri n := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Fin.sum_univ_castSucc,Fin.val_last,Nat.mul_succ,← Nat.sub_sub,add_assoc,
      lengthAt,Nat.sub_add_cancel (tri_mono (Nat.sub_le _ _))]
    exact ih

theorem plane_size (U : Actual v A f) (D : Div) (m : ℕ) :
    finrank K (Blocks v f A D m) =
      ∑ l, lengthAt (ordersOf A l * m) (ordersOf D l) := by
  rw [blocks_size U]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact Nat.eq_sub_of_add_eq (collapse _ _ _)

end
end EPI.Incidence.Coble.TwoWeights.CentralJets
