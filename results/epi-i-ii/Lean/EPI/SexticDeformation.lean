import EPI.JetPullback

/-! Every nonzero motion parameter takes the marked plane kernel into
the matrix kernel. At zero use the verified contact quotient injection. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
open EPIShared.ActualAtSitesMatrix BiranII Module
variable {d m t w h : ℕ}
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem packet_path (c l r : K) (e : Contact) (a : BasisIndex d) :
    packet a (C r) (sw c) ((alongX c l e).eval (C r)) ((alongY c l e).eval (C r)) =
      C r ^ (d/6) * (pathForm c l e a).eval (C r) := by
  rw [packet,along_value,mul_pow,path_eval]
  conv_rhs => lhs; rw [← Nat.sub_add_cancel (power_le a),pow_add]
  ring

theorem combo_path (c l r : K) (e : Contact) (v : BasisIndex d → K) :
    combination C v (C r) (sw c) ((alongX c l e).eval (C r)) ((alongY c l e).eval (C r)) =
      C r^(d/6) * sectionAt (pathForm c l e) r v := by
  rw [combination,sectionAt,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [packet_path,mul_left_comm]

theorem pull_motion (c r : K) (nz : r ≠ 0) (v : BasisIndex d → K)
    (h : atSites (fun _ : Fin 10 => m) (moving c r) (d+1) (lower r d v) = 0) :
    (atParam (motion c d m) r).mulVecLin v = 0 := by
  rw [PolynomialJet.atSites_iff_ideal,lower_apply] at h
  rw [motion_iff]
  intro e i
  have g := through c (sample K i) r e
  have z := path_order (sw_ne c e) g.1 g.2 (h (number e))
  rw [combo_path,(((isUnit_iff_ne_zero.mpr nz).map C).pow (d/6)).dvd_mul_left] at z
  exact z

theorem plane_le_special (c : K) (d m : ℕ) :
    genericDim (fun _ : Fin 10 => m) (d+1) ≤
      finrank K (LinearMap.ker (atParam (motion c d m) 0).mulVecLin) :=
  degenerate _ (moving c) _ (fun r => lower r d) (pull_motion c)

theorem plane_le_target (c : K)
    (hw : d = 6*(d/6)+w) (ht : m+t = 2*(d/6)) (hh : 6*d+2*(d/6) = 20*m+h) :
    genericDim (fun _ : Fin 10 => m) (d+1) ≤ finrank K (target c h (d/6) t w) :=
  (plane_le_special c d m).trans (good_bound (fun v a => (motion_special c v).mp a) hw ht hh)

end
end EPI.Roster.Direct
