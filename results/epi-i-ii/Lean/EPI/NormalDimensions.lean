import EPI.NormalCokernel

/-! For the marked sextic the obstruction spaces in degrees six and ten have dimensions three and one. This uses their actual jet maps. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Cusp
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

open Module
variable {e : FieldOfDefinition →+* K} {d m n : ℕ} {a : Div}

variable {i : Fin 9} {j : Ten} {b : Branch} {Q U : H 2 K}

open EPIShared.ActualAtSitesMatrix
variable {u : LocalData K}

theorem j_one [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    h0 (site (point e)) J = 1 := by
  obtain ⟨_,h,k⟩ := marked_equation e
  have m : pair J J < 0 := by simp [pair,J]
  rw [h.fixed (sites_injective e) k m,sub_self,h0_zero]

theorem j_rows : BiranII.jetLength (ordersOf J) = 30 := by
  simp [BiranII.jetLength,ordersOf,J,BiranII.tri]

variable [CharZero K] [IsAlgClosed K]

theorem j_dim (e : FieldOfDefinition →+* K) :
    finrank K (Coker (site (point e)) J) = 3 := by
  have k := coker_rank (site (point e)) J (by decide)
  rw [j_one,j_rows,show BiranII.tri (J.1.toNat+1) = 28 by decide] at k
  omega

theorem decic_dim (e : FieldOfDefinition →+* K) :
    finrank K (Coker (site (point e)) decic) = 1 := by
  have k := coker_rank (site (point e)) decic (by decide)
  rw [decic_three,← card_row,decic_rows,show BiranII.tri (decic.1.toNat+1) = 66 by decide] at k
  omega

def scalar (e : FieldOfDefinition →+* K) : Coker (site (point e)) decic ≃ₗ[K] K :=
  LinearEquiv.ofFinrankEq _ _ (by rw [decic_dim,finrank_self])

end
end EPI.Incidence.Coble.Normal
