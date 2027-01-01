import EPI.FiveData.Ray1K0
import EPI.FiveData.Ray1K1
import EPI.FiveData.Ray1K2
import EPI.FiveData.Ray1K3
import EPI.FiveData.Ray1K4
import EPI.RayJet

/-! The single distinguished class. The five minors have total rank
649 on the entire 650 by 649 rectangle. No rank assumption remains. -/
namespace EPI.Roster.Five
open EPI.Sextic EPI.Sextic.Sample EPI.Roster.Rect Matrix Module LinearMap
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩
open BiranII EPIShared.ActualAtSitesMatrix
set_option maxRecDepth 65536

def widths : Fin 5 → ℕ := ![130,130,130,130,129]

theorem single_minors (k : Fin 5) : Minor 58 10 3 56 3 k.val (widths k) := by
  fin_cases k
  · exact Ray1K0.verified
  · exact Ray1K1.verified
  · exact Ray1K2.verified
  · exact Ray1K3.verified
  · exact Ray1K4.verified

theorem single_rank : (reduced 58 10 3 56 3).rank = 649 := by
  have h := rank_lower widths single_minors
  have sz : ∑ k, widths k = 649 := by rw [Fin.sum_univ_five];decide
  rw [sz] at h
  apply le_antisymm _ h
  refine (rank_le_card_width _).trans_eq ?_
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

theorem single_strip : Strip (↑(6663 : ℕ)) (↑(2107 : ℕ)) := by
  unfold Strip
  decide +kernel

theorem single_dimension : genericDim (fun _ : Fin 10 => 2107) 6664 = 0 := by
  have h := plane_dim_le single_strip
  change genericDim _ 6664 ≤ (58+1)*(10+1) - (reduced 58 10 3 56 3).rank at h
  rw [single_rank] at h
  exact Nat.eq_zero_of_le_zero h

theorem single_generic (K : Type*) [Field K] [CharZero K] :
    genericExact K (fun _ : Fin 10 => 2107) 6664 :=
  exact_of_bound K (D := 6663) single_dimension.le (Nat.zero_le _)

theorem single_plane_rank : genericRank (fun _ : Fin 10 => 2107) 6664 = 22207780 := by
  have a := single_dimension
  have b := genericRank_le_tri (fun _ : Fin 10 => 2107) 6664
  rw [genericDim,ray_size.1] at a
  rw [ray_size.1] at b
  omega

end
end EPI.Roster.Five
