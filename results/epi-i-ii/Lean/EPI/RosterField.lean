import EPI.RosterLift

namespace EPI.Roster
open PaperIFiveSextic PaperISexticLift EPIPaperISexticProj
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime1021⟩

abbrev Frac := ℚ_[1021]
abbrev inc : R →+* Frac := algebraMap R Frac

theorem injective : Function.Injective inc := IsFractionRing.injective R Frac

theorem ratio_residue (d : ActualE0FiveLiftRoster R π) (i : Fin 2) :
    π (d.quotient i) = ratio i := by
  have h : ∀ j, baseA j ≠ 0 := by decide +kernel
  apply mul_right_cancel₀ (h i)
  rw [(ratio_simple i).2.2.1,← d.seed_residue i,← map_mul,d.mate_residue]

theorem roster_unique (d e : ActualE0FiveLiftRoster R π) : d = e := by
  have q : d.quotient = e.quotient := by
    funext i
    exact (lifted_ratio i).unique ⟨d.quotient_quartic i,ratio_residue d i⟩
      ⟨e.quotient_quartic i,ratio_residue e i⟩
  have s : d.seed = e.seed := by
    funext i
    exact (lift_seed i (ratio_residue d i)).unique ⟨d.seed_relation i,d.seed_residue i⟩
      ⟨by rw [q,e.seed_relation],e.seed_residue i⟩
  have r : d.rotation = e.rotation := by
    funext i
    exact (lift_rotation i).unique ⟨d.rotation_fifth i,d.rotation_residue i⟩
      ⟨e.rotation_fifth i,e.rotation_residue i⟩
  cases d
  cases e
  exact ActualE0FiveLiftRoster.mk.injEq .. |>.mpr ⟨s,q,r⟩

theorem pairs (i : ActualE0PairIndex) :
    let a := inc (roster.left i)
    let b := inc (roster.right i)
    (a^6+a)*b^2=(b^6+b)*a^2 ∧ (89*a^5+1)*b^2=(89*b^5+1)*a^2 := by
  dsimp only
  rw [roster.right_parameter inc]
  exact originalPair _ _ (roster.left_E0 inc i) (roster.quotient_E0 inc i)

theorem distinct : Function.Injective (fun t => (inc (roster.branch t))^2) :=
  roster.branch_square_injective inc injective

theorem nonzero (t) : inc (roster.branch t) ≠ 0 :=
  roster.branch_nonzero inc injective t

end
end EPI.Roster
