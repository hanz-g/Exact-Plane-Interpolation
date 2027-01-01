import EPISharedNilpotentDefect
import EPIPaperIFiniteLinkedComparison
import EPIPaperIJointSpecialFibre

/-! The joint image of a finite lift modulo the two reference
ideals. The ambient quotient is infinite-dimensional, but the
joint image factors through finitely many rows. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals
open LinearMap
variable {A B : Div}

def approxColumn (D : Div) (b : Ten → PowerSeries K × PowerSeries K) (w : ℕ) :
    approxSpace D b w →ₗ[K] coeffRing K :=
  (planeColumn K D).comp ((approxSpace D b w).restrictScalars K).subtype

def approxRed (D : Div) (b : Ten → PowerSeries K × PowerSeries K) (w : ℕ) :=
  (centralAlg K).toLinearMap.comp (approxColumn D b w)

def shiftT (D : Div) (b : Ten → PowerSeries K × PowerSeries K) (w : ℕ) :
    approxSpace D b w →ₗ[K] approxSpace D b w where
  toFun z := (PowerSeries.X : PowerSeries K) • z
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _

theorem read_shift (z : approxSpace D b w) :
    approxColumn D b w (shiftT D b w z) = tau K * approxColumn D b w z := by
  have h := column_power z.val 1
  rw [pow_one,pow_one] at h
  exact h

theorem red_range (D : Div) (b : Ten → PowerSeries K × PowerSeries K) (w : ℕ) :
    range (approxRed D b w) = residues D b w := by
  ext f
  rw [mem_residues]
  exact ⟨fun ⟨z,h⟩ => ⟨z.val,z.property,h⟩,fun ⟨z,h,e⟩ => ⟨⟨z,h⟩,e⟩⟩

theorem red_shift (z : approxSpace D b w) :
    approxRed D b w (shiftT D b w z) = 0 := by
  change fibre K (approxColumn D b w (shiftT D b w z)) = 0
  rw [read_shift,map_mul,(parameter K).vanish,zero_mul]

def obstruction (D : Div) (b : Ten → PowerSeries K × PowerSeries K) (w : ℕ)
    (x y : coeffRing K) (q p a c : ℕ) :=
  ((symbolMap x q (q*a-1)).prod (symbolMap y p (p*c-1))).comp (approxColumn D b w)

theorem lower_read (z : CoeffCol D → PowerSeries K) (x : coeffRing K) (q : ℕ)
    {l : ℕ} (h : l ≤ w) :
    symbolMap x q l (planeRows K D w (packRows K D w z)) =
      symbolMap x q l (planeColumn K D z) := by
  rw [← sub_eq_zero,← map_sub,symbolMap,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact monotone_weight _ _ _ (Nat.succ_le_succ h) (columns_congr w x q)

theorem obstruction_fd (D : Div) (b : Ten → PowerSeries K × PowerSeries K)
    (x y : coeffRing K) (wf : q*a ≤ w) (ws : p*c ≤ w) :
    FiniteDimensional K (range (obstruction D b w x y q p a c)) := by
  let V := (symbolMap x q (q*a-1)).prod (symbolMap y p (p*c-1))
  apply Submodule.finiteDimensional_of_le (S₂ := range (V.comp (planeRows K D w)))
  rintro _ ⟨z,rfl⟩
  exact ⟨packRows K D w z.val,Prod.ext (lower_read z.val x q (by omega : q*a-1 ≤ w))
    (lower_read z.val y p (by omega : p*c-1 ≤ w))⟩

theorem obstruction_zero (z : approxSpace D b w) (hq : 0 < q) (hp : 0 < p)
    (ha : 0 < a) (hc : 0 < c) :
    obstruction D b w x y q p a c z = 0 ↔
      approxColumn D b w z ∈ initialWeightIdeal x (tau K) q (q*a) ∧
      approxColumn D b w z ∈ initialWeightIdeal y (tau K) p (p*c) := by
  rw [Prod.ext_iff]
  change symbolMap x q (q*a-1) (approxColumn D b w z) = 0 ∧
    symbolMap y p (p*c-1) (approxColumn D b w z) = 0 ↔ _
  simp only [symbolMap,
    Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,Nat.sub_add_cancel (Nat.mul_pos hq ha),
    Nat.sub_add_cancel (Nat.mul_pos hp hc)]
  rfl

end
end EPI.Incidence.Coble.TwoWeights
