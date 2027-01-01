import EPIEllipticMarkedCubicOldRatio

/-! The two first-order restrictions of an actual homogeneous cubic to the old parameter line, in their native charts. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]
local notation "ε₀" => (DualNumber.eps : DualNumber K)
local notation "inK" => TrivSqZeroExt.inlHom K K

def atEnd (p : BinaryForm K 3) (b : Bool) : K :=
  if b then value p 1 0 else value p 0 1

def endTerm (p : BinaryForm K 3) (b : Bool) : K :=
  if b then term p 2 else term p 1

def oldJet (p : BinaryForm K 3) (b : Bool) : DualNumber K :=
  MvPolynomial.eval₂Hom inK (if b then ![1,ε₀] else ![ε₀,1]) p.val

theorem old_jet (p : BinaryForm K 3) (b : Bool) :
    oldJet p b = inK (atEnd p b) + inK (endTerm p b) * ε₀ := by
  have h : ε₀ ^ 3 = 0 := by rw [pow_succ,DualNumber.eps_pow_two,zero_mul]
  unfold oldJet
  conv_lhs => rw [binaryForm_eq_sum_its_monomials, map_sum, Fin.sum_univ_four]
  cases b <;>
    simp only [Bool.false_eq_true,↓reduceIte,binary_monomial_eq_two_powers,map_mul,
      map_pow,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',
      Matrix.cons_val_zero, Matrix.cons_val_one,atEnd,endTerm,cubic_value]
  all_goals norm_num [term,DualNumber.eps_pow_two,h]
  exact add_comm _ _

theorem read_jet (p : BinaryForm K 3) (b : Bool) :
    (oldJet p b).fst = atEnd p b ∧ (oldJet p b).snd = endTerm p b := by
  simp [old_jet]

end
end EPI.Elliptic.MarkedCubic
