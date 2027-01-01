import EPI.NestedCertificate

/-! A small strip certificate uses only membership in the strip,
the computed parameters, and the five proved column-rank bounds. -/
namespace EPI.Roster.Five
open EPI.Sextic EPI.Sextic.Sample EPI.Roster.Rect Matrix Module LinearMap
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩
open EPIShared.ActualAtSitesMatrix BiranII

def CheckedAt (m : ℕ) : Prop :=
  ∀ d : ℕ, Strip d m → genericDim (fun _ : Fin 10 => m) (d+1) ≤ (χ d m).toNat

def Checked (ms : List ℕ) := ∀ m ∈ ms, CheckedAt m

theorem Checked.cons {m : ℕ} {ms : List ℕ} (h : CheckedAt m) (g : Checked ms) :
    Checked (m::ms) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|b
  · exact h
  exact g _ b

theorem Checked.nil : Checked [] := fun _ h => False.elim (List.not_mem_nil h)

theorem Checked.append {ms ns : List ℕ} (a : Checked ms) (b : Checked ns) :
    Checked (ms ++ ns) := by
  intro m hm
  exact (List.mem_append.mp hm).elim (a _) (b _)

theorem CheckedAt.exact {m d : ℕ} (g : CheckedAt m) (a : Strip d m)
    (K : Type*) [Field K] [CharZero K] :
    genericExact K (fun _ : Fin 10 => m) (d+1) :=
  exact_of_bound K (g d a) le_rfl

theorem CheckedAt.eq {m d : ℕ} (g : CheckedAt m) (a : Strip d m) :
    genericDim (fun _ : Fin 10 => m) (d+1) = (χ d m).toNat :=
  le_antisymm (g d a) (Direct.ten_lower _ _)

theorem pass {H Q L w n₀ n₁ n₂ n₃ n₄ : ℕ} {U : ℤ}
    (m d : ℕ) (a : Strip d m)
    (ph : (h d m).toNat = H) (pq : (p d m).toNat = Q)
    (pu : u d m = U) (pl : limit d m = L) (pw : (remainder d m).toNat = w)
    (g : (H+1)*(Q+1) - (n₀+n₁+n₂+n₃+n₄) ≤ (χ d m).toNat)
    (b₀ : Minor H Q U L w 0 n₀) (b₁ : Minor H Q U L w 1 n₁)
    (b₂ : Minor H Q U L w 2 n₂) (b₃ : Minor H Q U L w 3 n₃)
    (b₄ : Minor H Q U L w 4 n₄) : CheckedAt m := by
  intro e he
  have e₀ : e = d := Int.ofNat_injective (he.unique a)
  subst e
  have b (i : Fin 5) : Minor H Q U L w i.val (![n₀,n₁,n₂,n₃,n₄] i) := by
    fin_cases i
    · exact b₀
    · exact b₁
    · exact b₂
    · exact b₃
    · exact b₄
  have r := rank_lower _ b
  rw [Fin.sum_univ_five] at r
  change n₀+n₁+n₂+n₃+n₄ ≤ _ at r
  have t := plane_dim_le a
  rw [ph,pq,pu,pl,pw] at t
  exact t.trans ((Nat.sub_le_sub_left r _).trans g)

end
end EPI.Roster.Five
