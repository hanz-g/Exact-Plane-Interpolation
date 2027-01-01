import EPI.SexticPairModel

/-! The full relaxed system equals the original sextic system for every
subset. The target length will nevertheless depend on the subset. -/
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

theorem relaxed_row (b : Bool) (p : K × K) (n : ℕ)
    (l : (pair K b).orders = ⟨n+1,0,0,0⟩) (f : R K) :
    withOrders (pair K b) p (orderAt (pair K) ∅ S ∅ b) f →
      f ∈ markedIdeal p ^ n ∧ three K b ∣ top n (shift p f) := by
  rw [lower_at,l,← lower]
  split
  · exact id
  rw [plain]
  exact accept p b n

theorem relaxed_in (b : Bool) (p : K × K) (n : ℕ)
    (l : (pair K b).orders = ⟨n+1,0,0,0⟩) (f : R K)
    (h : f ∈ markedIdeal p ^ (n+1)) :
    withOrders (pair K b) p (orderAt (pair K) ∅ S ∅ b) f := by
  rw [lower_at,l]
  split
  · exact accept p b n h
  · exact (plain p b (n+1)).mpr h

theorem relaxed_model :
    model K (orderAt (pair K) ∅ S ∅) = ordinary K 6 5 4 := by
  ext f
  rw [model_iff,ordinary_iff]
  constructor
  · rintro ⟨d,x,a,b⟩
    obtain ⟨u,p⟩ := relaxed_row K S false (A K) 4 rfl f a
    obtain ⟨v,q⟩ := relaxed_row K S true (B K) 3 rfl f b
    have e := unchanged d u v p q
    exact ⟨d,e.1,e.2,x⟩
  rintro ⟨h,a,b,l⟩
  exact ⟨h,l,relaxed_in K S false (A K) 4 rfl f a,relaxed_in K S true (B K) 3 rfl f b⟩

end Sextic

end
end EPI.Quartet
