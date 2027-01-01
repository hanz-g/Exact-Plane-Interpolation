import EPI.RosterAlgebraic
import EPI.RankLocus
import EPI.SexticDiagonal

/-! Unit denominators and specialization of minors inside the
algebraic part of the 1021-adic integers. -/
namespace EPI.Roster
open EPIPaperISexticProj EPIShared.MarkedRankOpen EPI.Sextic.Sample
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩

theorem unit_iff {a : O} : IsUnit a ↔ reduce a ≠ 0 := by
  constructor
  · exact fun h => (h.map reduce).ne_zero
  intro h
  have u : IsUnit a.val := PadicLift.unit_iff.mp h
  obtain ⟨w,hw⟩ := isUnit_iff_dvd_one.mp u
  have e : inc w = (inc a.val)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul,← hw,map_one]
  have z : w ∈ O := mem_O.mpr (e.symm ▸ (mem_O.mp a.property).inv)
  exact isUnit_iff_dvd_one.mpr ⟨⟨w,z⟩,Subtype.ext hw⟩

open Classical in
def invO (a : O) : O := if h : IsUnit a then ↑(h.unit⁻¹) else 0

theorem mul_invO {a : O} (h : reduce a ≠ 0) : a * invO a = 1 := by
  rw [invO,dite_eq_left (unit_iff.mpr h)]
  exact (unit_iff.mpr h).mul_val_inv

theorem map_invO {K : Type*} [Field K] (φ : O →+* K) {a : O}
    (h : reduce a ≠ 0) : φ (invO a) = (φ a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul,mul_invO h,map_one]

theorem specialized_rank {I J K S T : Type*} [CommRing S] [Field K] [Field T]
    [Finite I] [Finite J] (M : Matrix I J S)
    (ρ : S →+* T) (φ : S →+* K) (inj : Function.Injective φ) :
    (M.map ρ).rank ≤ (M.map φ).rank := by
  obtain ⟨i,j,h⟩ := (le_rank_iff_minor M ρ).mp le_rfl
  refine (le_rank_iff_minor M φ).mpr ⟨i,j,(map_ne_zero_iff φ inj).mpr ?_⟩
  exact fun e => h (by rw [e,map_zero])

def point (e : Contact) : O := model.branch (e.2.2,e.2.1,e.1)

theorem reduce_point (e : Contact) : reduce (point e) = atBranch e.1 e.2.1 e.2.2 := by
  rw [point,model.branch_residue]
  have h : ∀ j i s, PaperIFiveSextic.root (s,i,j) = atBranch j i s := by decide +kernel
  exact h _ _ _

theorem point_nonzero (e : Contact) : reduce (point e) ≠ 0 := by
  rw [point,model.branch_residue]
  exact PaperIFiveSextic.nonzero20 _

theorem point_separated {K : Type*} [Field K] (φ : O →+* K) (inj : Function.Injective φ) :
    Function.Injective (fun e => -(φ (point e))) := by
  intro e f h
  apply opposite_inj
  unfold opposite
  rw [← reduce_point,← reduce_point,inj (neg_injective h)]

end
end EPI.Roster
