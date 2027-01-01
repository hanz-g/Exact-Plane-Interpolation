import EPI.CriteriaNorm

/-! The nonspecial alternatives in the proof of Theorem 10.1. Work in
natural numbers with the exact unmodified index and the actual relaxed cokernel. -/

namespace EPI.Quartet.Criteria
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false

theorem rank_cases {k z l D x y a f g b m n s : ℕ}
    (index : k+l = D+z) (u : x ≤ k) (v : y ≤ z)
    (h : y = a+l-(D+b)) (l₁ : l ≤ m+f) (l₂ : l ≤ n+g+b)
    (e : 0 < x+f → D < x+f+m → 0 < a+g → D < a+g+n →
      4*(x+f)+4*(a+g)+4*l ≤ 4*D+4*(f+g+b+s)) :
    x+y ≤ max k z+s := by
  by_cases i : x = 0
  · omega
  by_cases j : y = 0
  · omega
  by_cases r : D < x+f+m
  · by_cases t : a+g = 0
    · omega
    by_cases w : D < a+g+n
    · have e' := e (by omega) r (by omega) w
      omega
    omega
  omega

theorem combine_estimates {H G : ℕ → ℕ} {d l m n σ τ a b p f g y s : ℕ}
    (q : 2*m = σ + a) (r : 2*n = τ + b)
    (t : ∀ i j : ℕ, σ ≤ i^2 → τ ≤ j^2 →
      4*l + 2*p ≤ σ+τ+4*(f+g+y+s)+i+j)
    (x : Estimate H m d σ (a+p)) (w : Estimate G n d τ (b+p)) :
    4*H (d+1)+4*G (d+1)+4*l ≤ 4*tri (d+1)+4*(f+g+y+s) := by
  obtain ⟨i,h,u⟩ := x
  obtain ⟨j,k,v⟩ := w
  have c := t i j h k
  omega

end
end EPI.Quartet.Criteria
