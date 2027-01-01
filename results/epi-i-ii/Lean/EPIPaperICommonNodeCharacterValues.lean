import EPIPaperIActualTwistedCharacterSpecialization
import EPIPaperIActualTwistedBranchCharacter
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-! I, §§7.1, 7.5. Compute the matching and unit conditions in the regular chart directly from the two coarse series with opposite residues. -/

namespace EPI.Incidence.Coble.TwistedNode
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {m r d : ℕ} {ξ : K}

section
/-! Read the actual closed-fibre value and the character of a coarse power series in the regular frame. -/
def regular (hm : m ≠ 0) (r : ℕ) (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.X ^ r * PowerSeries.expand m hm f

theorem regular_value (hm : m ≠ 0) (hr : r < m) (f : PowerSeries K) :
    (regular hm r f).constantCoeff = if r = 0 then f.constantCoeff else 0 := by
  rw [regular,← PowerSeries.coeff_zero_eq_constantCoeff_apply,branch_prefix_expand_coeff hm hr]
  simp only [Nat.zero_mod,Nat.zero_div,eq_comm,PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem regular_eigen (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0) (hr : r < m) (f : PowerSeries K) :
    PowerSeries.rescale ξ (regular hm r f) = ξ ^ r • regular hm r f :=
  (branch_character_coefficients h hm hr _).mpr fun n hn => by
    rw [regular,branch_prefix_expand_coeff hm hr,ite_eq_right hn]
end

section
/-! The opposite residues give the very same character on the two branches. Only the trivial character has a value to match. -/
variable (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0) (hr : r < m) (hd : d < m)
    (balance : m ∣ r + d)

include hr hd balance in
theorem opposite_zero : r = 0 ↔ d = 0 := by
  constructor
  · intro e
    exact Nat.eq_zero_of_dvd_of_lt (by simpa [e] using balance) hd
  · intro e
    exact Nat.eq_zero_of_dvd_of_lt (by simpa [e] using balance) hr

include h hm hd balance in
theorem opposite_eigen (g : PowerSeries K) :
    PowerSeries.rescale ξ⁻¹ (regular hm d g) = ξ ^ r • regular hm d g := by
  have e : ξ ^ r * ξ ^ d = 1 := by
    obtain ⟨k,t⟩ := balance
    rw [← pow_add,t,pow_mul,h.pow_eq_one,one_pow]
  rw [regular_eigen h.inv hm hd,inv_pow,← eq_inv_of_mul_eq_one_left e]

include hr hd balance in
theorem opposite_match (f g : PowerSeries K) :
    (regular hm r f).constantCoeff = (regular hm d g).constantCoeff ↔
      (r = 0 → f.constantCoeff = g.constantCoeff) := by
  simp only [regular_value hm hr,regular_value hm hd,← opposite_zero hr hd balance]
  by_cases h : r = 0 <;> simp [h]
end

section
/-! In actual coarse coordinates, lifting to the regular chart requires just one scalar equation for the trivial character and none for a nontrivial character. -/
variable (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0) (hr : r < m) (hd : d < m)
    (balance : m ∣ r + d)

def Realizes (ξ : K) (hm : m ≠ 0) (r d : ℕ) (f g : PowerSeries K)
    (l : CompletedChart K) : Prop :=
  cyclicAction ξ l = ξ ^ r • l ∧
  branch K 0 l = regular hm r f ∧ branch K 1 l = regular hm d g

include h hr hd balance in
theorem chart_lift_iff (f g : PowerSeries K) :
    (∃ l : CompletedChart K, Realizes ξ hm r d f g l) ↔
      (r = 0 → f.constantCoeff = g.constantCoeff) := by
  rw [← opposite_match hm hr hd balance f g]
  unfold Realizes
  rw [character_specialization_surjective h hm,regular_eigen h hm hr,
    opposite_eigen h hm hd balance]
  simp

abbrev SpecialChart (K : Type*) [Field K] := CompletedChart K ⧸ Ideal.span {parameter K}

abbrev specialize (K : Type*) [Field K] : CompletedChart K →+* SpecialChart K :=
  Ideal.Quotient.mk (Ideal.span {parameter K})

theorem Realizes.same_special {f g : PowerSeries K} {l l' : CompletedChart K}
    (p : Realizes ξ hm r d f g l) (q : Realizes ξ hm r d f g l') :
    specialize K l = specialize K l' := by
  apply specialBranches_injective K
  rw [specialize,specialBranches_mk,specialBranches_mk,p.2.1,q.2.1,p.2.2,q.2.2]
end

section
/-! A coordinate is a unit in the regular chart precisely when it has trivial character and nonzero coarse value. -/
variable {hm : m ≠ 0} {f g : PowerSeries K} {l : CompletedChart K}

theorem branch_constant (i : Fin 2) (k : CompletedChart K) :
    (branch K i k).constantCoeff = MvPowerSeries.constantCoeff k := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, branch_coeff, Finsupp.single_zero,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem Realizes.isUnit_iff (p : Realizes ξ hm r d f g l) (hr : r < m) :
    IsUnit l ↔ r = 0 ∧ f.constantCoeff ≠ 0 := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff,← branch_constant 0 l,p.2.1,
    regular_value hm hr,isUnit_iff_ne_zero]
  by_cases h : r = 0 <;> simp [h]

theorem Realizes.special_unit_iff (p : Realizes ξ hm r d f g l) (hr : r < m) :
    IsUnit (specialize K l) ↔ r = 0 ∧ f.constantCoeff ≠ 0 := by
  constructor
  · intro u
    have v := (u.map (specialBranches K)).map (RingHom.fst (PowerSeries K) (PowerSeries K))
    change IsUnit (branch K 0 l) at v
    have w := v.map PowerSeries.constantCoeff
    rw [branch_constant] at w
    exact (p.isUnit_iff hr).mp (MvPowerSeries.isUnit_iff_constantCoeff.mpr w)
  · intro u
    exact ((p.isUnit_iff hr).mpr u).map (specialize K)
end

end
end EPI.Incidence.Coble.TwistedNode
