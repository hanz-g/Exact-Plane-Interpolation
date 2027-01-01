import EPI.SexticOddIndex

/-! Specialize the finite polynomial model directly at the two ordered
quartets and the four single points. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap EPI.Plane EPIShared.ActualAtSitesMatrix
namespace Sextic
variable {p q r : K × K} {i j n : ℕ}

open Cluster
variable (K : Type*) [Field K] [CharZero K]
  (S : Finset (Odd (pair K)))

def model (p : Bool → Orders) :=
  planeSystem (marks K) (fun _ => 1) (pair K) 6 p

theorem model_iff (f : R K) (p : Bool → Orders) :
    f ∈ model K p ↔ f.totalDegree ≤ 6 ∧ (∀ i, f ∈ markedIdeal (simple K i)) ∧
      withOrders (pair K false) (A K) (p false) f ∧
      withOrders (pair K true) (B K) (p true) f := by
  rw [model,mem_planeSystem]
  simp only [marks,Sum.elim_inl,Sum.elim_inr,pow_one,Bool.forall_bool]
  rfl

theorem base_model : model K (fun b => (pair K b).orders) = ordinary K 6 5 4 := by
  ext f
  rw [model_iff,ordinary_iff]
  have a : (pair K false).orders = ⟨5,0,0,0⟩ := rfl
  have b : (pair K true).orders = ⟨4,0,0,0⟩ := rfl
  rw [a,b,plain,plain]
  tauto

theorem test_raised (b : Bool) (p : K × K) (f : R K) :
    withOrders (pair K b) p (orderAt (pair K) S ∅ ∅ b) f ↔
      f ∈ markedIdeal p ^ ((v b).l + if named K b ∈ S then 1 else 0) := by
  rw [raise_at]
  split
  · exact plain p b ((v b).l+1)
  · exact plain p b ((v b).l)

theorem raised_model : model K (orderAt (pair K) S ∅ ∅) =
    ordinary K 6 (5 + if named K false ∈ S then 1 else 0)
      (4 + if named K true ∈ S then 1 else 0) := by
  ext f
  rw [model_iff,ordinary_iff,test_raised,test_raised,
    show (v false).l = 5 by rfl,show (v true).l = 4 by rfl]
  tauto

end Sextic

end
end EPI.Quartet
