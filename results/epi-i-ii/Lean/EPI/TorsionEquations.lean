import EPI.TorsionSectionLift
import EPI.CobleFamilyPencil

/-! A lift of the unique member is again a prime equation with exact multiplicities. The two equations need no simultaneous choice of normalization. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

theorem Coeff.ne (h : Coeff p f g) (j : f ≠ 0) : g ≠ 0 := by
  intro e
  subst g
  apply j
  ext i
  exact (h i).unique ((polynomialLink p).zero i)

theorem actual_of_one (h : h0 v a = 1) (t : Actual v a f) (q : Prime f)
    (l : r ∈ sections v a) (m : r ≠ 0) : Actual v a r ∧ Prime r := by
  rw [h0_eq t.effective.1] at h
  have u : Submodule.span K {f} = sections v a := by
    apply Submodule.eq_of_le_of_finrank_le (by rw [Submodule.span_singleton_le_iff_mem];exact t.mem)
    rw [h,finrank_span_singleton t.nz]
  rw [← u,Submodule.mem_span_singleton] at l
  obtain ⟨c,rfl⟩ := l
  have j : c ≠ 0 := fun e => m (by rw [e,zero_smul])
  have b : IsUnit (C c : R K) := (isUnit_iff_ne_zero.mpr j).map C
  rw [MvPolynomial.smul_eq_C_mul]
  exact ⟨by simpa only [zero_add] using (actual_unit v b).mul t,
    (associated_unit_mul_right f _ b).prime q⟩

open Marked
variable [CharZero K] [IsAlgClosed K] [IsAlgClosed L] {e : FieldOfDefinition →+* K}

theorem MarkedPair.equations (t : MarkedPair p (site (point e)) w) (u : Primitive a) :
    ∃ f g, Actual (site (point e)) a f ∧ Prime f ∧ Actual w a g ∧ Prime g ∧ Coeff p f g := by
  have h := sample_bound e
  have i := sites_injective e
  obtain ⟨f,s,j⟩ := u.equation h i
  obtain ⟨g,m,q⟩ := t.sectionLift (full_primitive h i u (u.sample_one e)) s.mem
  obtain ⟨r,l,b⟩ := u.equation (h.transfer t.dim) (t.inj i)
  obtain ⟨z,y⟩ := actual_of_one (u.first e t.dim) l b m (q.ne s.nz)
  exact ⟨f,g,s,j,z,y,q⟩

end
end EPI.Incidence.Coble.Torsion
