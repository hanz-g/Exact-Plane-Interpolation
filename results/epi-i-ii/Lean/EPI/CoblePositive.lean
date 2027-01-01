import EPI.TorsionDichotomy

/-! A prime with positive canonical intersection is represented in the affine plane. Multiplying by the canonical neighbour gives a nonzero restriction on the primitive curve. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

variable {f g : R K} {z : Div}

open Module EPI.Incidence.Coble.Torsion
variable {q n : ℕ}

theorem Component.positive_affine (c : Component v b) (k : 0 < Kdot b) :
    ∃ g, Actual v b g ∧ Prime g := by
  cases c with
  | atInfinity => simp [k_formula,plane] at k
  | exceptional i => simp at k
  | curve t p => exact ⟨_,t,p⟩

theorem Actual.adjacent_not_dvd (u : Actual v a f) (d : 0 ≤ (a+canonical).1)
    (j : g ∈ sections v (a+canonical)) (l : g ≠ 0) : ¬f ∣ g := by
  rintro ⟨r,rfl⟩
  have h := u.forward l d j
  rw [add_sub_cancel_left] at h
  exact (show ¬(0:ℤ) ≤ canonical.1 by decide) h.1

theorem Actual.adjacent_restriction (u : Actual v a f) (t : Null a) :
    W v f (a+canonical) ≠ ⊥ := by
  obtain ⟨d,r,m,e⟩ := t.adjacent v
  exact (Submodule.ne_bot_iff _).mpr ⟨_,mem_W.mpr ⟨_,m,rfl⟩,
    mt res_zero.mp (u.adjacent_not_dvd d m e)⟩

theorem projected_relation (h : projection b = q • a) (l : Kdot b = n) :
    b + n • (a+canonical) = (q+n) • a := by
  rw [projection,l,natCast_zsmul] at h
  rw [smul_add,add_smul,← h]
  abel

theorem Actual.positive_restriction (u : Actual v a f) (p : Prime f) (t : Null a)
    (c : Component v b) (k : 0 < Kdot b) (h : projection b = q • a)
    (l : Kdot b = n) : W v f ((q+n) • a) ≠ ⊥ := by
  let := in_domain p
  obtain ⟨g,j,y⟩ := c.positive_affine k
  have x : res f g ≠ 0 := by
    intro e
    have z := u.same_prime p j y (res_zero.mp e)
    rw [← z,t.orth] at k
    omega
  have d := (t.adjacent v).1
  obtain ⟨r,m,o⟩ := (Submodule.ne_bot_iff _).mp (u.adjacent_restriction t)
  have i : r^n ∈ W v f (n • (a+canonical)) := by
    have m' : r ∈ layer v f (a+canonical) 0 := by rwa [layer,twist_zero]
    simpa only [layer,mul_zero,twist_zero] using layer_power d m' n
  rw [← projected_relation h l]
  exact (Submodule.ne_bot_iff _).mpr
    ⟨_,restriction_mul j.effective.1 (multiple_degree d n) (mem_W.mpr ⟨g,j.mem,rfl⟩) i,
      mul_ne_zero x (pow_ne_zero _ o)⟩

end
end EPI.Incidence.Coble
