import EPI.DirectionsPolynomial

/-! Part II (7.6), (9.1), and Corollary 10.3 in plane polynomial coordinates. The degree d is
ordinary degree, with d+1 layers. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap EPI.Plane EPIShared.ActualAtSitesMatrix
namespace Cluster
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [CharZero K]
  (u : J ⊕ I → K × K) (n : J → ℕ) (q : I → Cluster K) (d : ℕ)

open EPI.Matching

def hZero (A B : Finset (Odd q)) (S : Finset (Even q)) :=
  finrank K (planeSystem u n q d (orderAt q A B S))

def best (A B : Finset (Odd q)) :=
  Finset.univ.sup fun S : Finset (Even q) => hZero u n q d A B S - fee q S

def defect (B : Finset (Odd q)) :=
  best u n q d ∅ B + jetLength (totalWeight n q) - (tri (d+1) + inserted q B)

omit [Fintype J] in
theorem best_eq (A B : Finset (Odd q)) (h : Disjoint A B) :
    best u n q d A B = maximum (planeC u n (d+1)) q (planeF u (d+1)) A B := by
  rw [maximum_prescribed _ _ _ _ _ h,best]
  simp only [hZero,planeSystem_rank,fee]

theorem defect_eq (B : Finset (Odd q)) :
    defect u n q d B = loss (planeC u n (d+1)) q (planeF u (d+1)) B := by
  rw [defect,best_eq _ _ _ _ _ _ (by simp),loss,targetSize,BiranII.target_dimension,
    ← total_length,lower_dimension]

theorem polynomial_bound (e : Function.Injective u) :
    genericDim (totalWeight n q) (d+1) ≤ best u n q d ∅ ∅ := by
  rw [best_eq _ _ _ _ _ _ (by simp)]
  exact fixed_bound u n q _ e

def PolynomialTest : Prop :=
  ∀ A B : Finset (Odd q), Disjoint A B →
    best u n q d A ∅ + defect u n q d B ≤
      max (best u n q d ∅ ∅) (defect u n q d ∅) + spare (capacity q) A B

theorem polynomial_iff :
    PolynomialTest u n q d ↔ FixedTest (planeC u n (d+1)) q (planeF u (d+1)) := by
  simp only [PolynomialTest,FixedTest,defect_eq,best_eq _ _ _ _ _ ∅ (by simp)]

theorem polynomial_gluing (e : Function.Injective u) (h : PolynomialTest u n q d)
    (L : Type*) [Field L] [CharZero L] :
    genericExact L (totalWeight n q) (d+1) :=
  fixed_gluing u n q _ e ((polynomial_iff ..).mp h) L

end Cluster

end
end EPI.Quartet
