import EPI.DirectInstances
import EPI.SexticCertificate

/-! A single integral comparison for signed u, all remainders, and
all the matching rows including both constant terms at each translate. -/
namespace EPI.Roster.Five
open EPI.Sextic EPI.Sextic.Sample EPI.Roster.Rect Matrix Module LinearMap
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩
variable {K : Type*} [Field K] {d m : ℕ}

def integral (u : ℤ) (w : ℕ) (e : Contact) :=
  invO (den point e) ^ u.toNat * den point e ^ (-u).toNat * invO (point e) ^ (2*w)

theorem map_integral (φ : O →+* K) (u : ℤ) (w : ℕ) :
    φ ∘ integral u w = prefactor (φ ∘ point) (phi (φ ∘ point)) u w := by
  funext e
  rw [Function.comp_apply,integral,map_mul,map_mul,map_pow,map_pow,map_pow,
    map_invO φ (den_nz e),map_invO φ (point_nonzero e),map_den,prefactor,phi,
    Function.comp_apply,mul_inv,← pow_mul,inv_pow,inv_pow]
  have hn : den (φ ∘ point) e ≠ 0 := by
    rw [← map_den]
    exact ((unit_iff.mpr (den_nz e)).map φ).ne_zero
  congr 1
  have a : ((u.toNat : ℤ) - (-u).toNat) = u := by omega
  conv_rhs => rw [← a,zpow_sub₀ hn,zpow_natCast,zpow_natCast,inv_div]
  rw [div_eq_mul_inv,mul_comm]

def table (A : Contact → K) (H Q : ℕ) (u : ℤ) (L w : ℕ) :=
  full A (prefactor A (phi A) u w) (scale A) H Q u.toNat L

def integralTable (H Q : ℕ) (u : ℤ) (L w : ℕ) :=
  full point (integral u w) scaleO H Q u.toNat L

theorem table_map (φ : O →+* K) (H Q : ℕ) (u : ℤ) (L w : ℕ) :
    (integralTable H Q u L w).map φ = table (φ ∘ point) H Q u L w := by
  ext a ij
  cases a <;> simp only [integralTable,table,Rect.full,Rect.main,Rect.constants,map_apply,
    fromRows_apply_inl,fromRows_apply_inr,of_apply,Rect.map_row,map_integral,
    show φ ∘ scaleO = _ from funext (map_scaleO φ)]

def reduced (H Q : ℕ) (u : ℤ) (L w : ℕ) := table (reduce ∘ point) H Q u L w

theorem lift_rank (φ : O →+* K) (inj : Function.Injective φ) (H Q : ℕ) (u : ℤ) (L w : ℕ) :
    (reduced H Q u L w).rank ≤ (table (φ ∘ point) H Q u L w).rank := by
  rw [reduced,← table_map,← table_map]
  exact specialized_rank _ _ _ inj

variable (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]

theorem system_dim_le (H Q : ℕ) (u : ℤ) (L w : ℕ) :
    finrank K (system (coords K) (phi (coords K)) H Q u L w) ≤
      (H+1)*(Q+1) - (reduced H Q u L w).rank := by
  rw [system,solution_dimension (coords_separated K)]
  have g := (table (coords K) H Q u L w).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at g
  have e : (reduced H Q u L w).rank ≤ (table (coords K) H Q u L w).rank :=
    lift_rank (embed K) (embed_injective K) _ _ _ _ _
  unfold table at g e
  omega

open EPIShared.ActualAtSitesMatrix
theorem plane_dim_le (a : Strip d m) :
    genericDim (fun _ : Fin 10 => m) (d+1) ≤
      ((h d m).toNat+1)*((p d m).toNat+1) -
      (reduced (h d m).toNat (p d m).toNat (u d m) (limit d m) (remainder d m).toNat).rank :=
  (Direct.to_polynomial Direct.Ω a).trans (system_dim_le Direct.Ω _ _ _ _ _)

end
end EPI.Roster.Five
