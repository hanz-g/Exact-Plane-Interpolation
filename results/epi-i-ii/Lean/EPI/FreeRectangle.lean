import EPI.StripCertificate

/-! The direct comparison for arbitrary nonnegative bidegrees, with
any number of matching coefficients. It also covers points outside the
open strip whenever the relevant integer relations hold. -/
namespace EPI.Roster.Five
open EPI.Sextic EPI.Sextic.Sample EPI.Roster.Rect Matrix Module LinearMap
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩
open EPIShared.ActualAtSitesMatrix BiranII
open EPI.Roster.Direct EPI.Roster.Transform

structure Parameters (d m H P T w : ℕ) (U : ℤ) : Prop where
  residue : d = 6*(d/6)+w
  order : m+T = 2*(d/6)
  height : 6*d+2*(d/6) = 20*m+H
  degree : d/6+20*H = P+20*T
  opposite : U = (↑(2*H) : ℤ)-T

variable {d m H P T L w : ℕ} {U : ℤ}

theorem free_bound (a : Parameters d m H P T w U) (L : ℕ) :
    genericDim (fun _ : Fin 10 => m) (d+1) ≤
      (H+1)*(P+1) - (reduced H P U L w).rank := by
  have b := plane_le_target (0 : Ω) a.residue a.order a.height
  rw [target,show param (0 : Ω) = coords Ω by ext;exact add_zero _] at b
  exact b.trans ((Transform.dimension_le (coords_regular Ω) (phi_unit Ω)
    a.degree a.opposite L w).trans (system_dim_le Ω H P U L w))

theorem free_pass {n₀ n₁ n₂ n₃ n₄ N : ℕ} (a : Parameters d m H P T w U)
    (g : (H+1)*(P+1) - (n₀+n₁+n₂+n₃+n₄) ≤ N)
    (b₀ : Minor H P U L w 0 n₀) (b₁ : Minor H P U L w 1 n₁)
    (b₂ : Minor H P U L w 2 n₂) (b₃ : Minor H P U L w 3 n₃)
    (b₄ : Minor H P U L w 4 n₄) :
    genericDim (fun _ : Fin 10 => m) (d+1) ≤ N := by
  have b (i : Fin 5) : Minor H P U L w i.val (![n₀,n₁,n₂,n₃,n₄] i) := by
    fin_cases i
    · exact b₀
    · exact b₁
    · exact b₂
    · exact b₃
    · exact b₄
  have r := rank_lower _ b
  rw [Fin.sum_univ_five] at r
  change n₀+n₁+n₂+n₃+n₄ ≤ _ at r
  exact (free_bound a L).trans ((Nat.sub_le_sub_left r _).trans g)

end
end EPI.Roster.Five
