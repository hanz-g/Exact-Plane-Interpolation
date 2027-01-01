import EPI.SexticDeformation

/-! Unconditional comparison for the entire strip on the chosen
lifted sample, before and after the change of ruling. Either coordinate
is allowed. The source generic dimension is independent of the field. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
open EPI.Sextic EPIShared.ActualAtSitesMatrix Module
variable {d m : ℕ}

theorem strip_indices (a : Strip d m) :
    (q d m).toNat = d/6 ∧ d = 6*(d/6)+(remainder d m).toNat ∧
    m+(t d m).toNat = 2*(d/6) ∧ 6*d+2*(d/6) = 20*m+(h d m).toNat := by
  have rp := a.r_pos
  have xp := a.x_nonneg
  have p := (parameters d m).1
  have z := divisions d m
  have hm : 0 ≤ h d m := by unfold h s;omega
  have ht : 0 ≤ t d m := by unfold t;omega
  have b : h d m = 6*d+2*q d m-20*m := by unfold h q κ;ring
  omega

variable (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]

theorem comparison (c : K) (a : Strip d m) :
    genericDim (fun _ : Fin 10 => m) (d+1) ≤
      finrank K (ruledStrip (param c) (phi (coords K)) d m) := by
  obtain ⟨q₀,hw,ht,hh⟩ := strip_indices a
  rw [ruledStrip,q₀]
  exact plane_le_target c hw ht hh

theorem original_compare (a : Strip d m) :
    genericDim (fun _ : Fin 10 => m) (d+1) ≤ finrank K (standardRuled K d m) := by
  have z : param (0 : K) = coords K := by ext;exact add_zero _
  have g := comparison K 0 a
  rw [z] at g
  exact g

theorem shifted_compare (a : Strip d m) :
    genericDim (fun _ : Fin 10 => m) (d+1) ≤ finrank K (translatedRuled K d m) :=
  comparison K 1 a

theorem to_polynomial (a : Strip d m) :
    genericDim (fun _ : Fin 10 => m) (d+1) ≤ finrank K (Rect.standard K d m) :=
  (original_compare K a).trans_eq (stripEquiv (coords_regular K) (phi_unit K) a).finrank_eq

theorem to_translated (a : Strip d m) :
    genericDim (fun _ : Fin 10 => m) (d+1) ≤ finrank K (translated K d m) :=
  (shifted_compare K a).trans_eq (stripEquiv (shifted_regular K) (phi_unit K) a).finrank_eq

end
end EPI.Roster.Direct
