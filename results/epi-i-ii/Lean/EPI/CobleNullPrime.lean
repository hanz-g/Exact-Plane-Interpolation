import EPI.CobleResidual

/-! Part I, Lemma 4.2. Numerical classification of every prime having nonzero null projection
and positive canonical intersection in a marked local deformation. No relative Picard or formal
completion hypothesis. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

variable {f g : R K} {z : Div}

open Module EPI.Incidence.Coble.Torsion
variable {q n : ℕ}

variable {L S : Type*} [Field L] [CommRing S] {p : Place S K L}
    {w : Ten → L × L} {e : FieldOfDefinition →+* K}
variable [CharZero K] [IsAlgClosed K] [IsAlgClosed L]

theorem Primitive.parity (u : Primitive a) (t : MarkedPair p (site (point e)) w)
    (c : Component w b) (k : 0 < Kdot b) (h : projection b = q • a) (l : Kdot b = n) :
    Even (q+n) ∧ h0 w (a+a) = 2 := by
  obtain ⟨_,g,_,_,z⟩ := t.frame u
  have r := z.right.positive_restriction z.prime' u.toNull c k h l
  have r' : tower w g a (q+n) 0 ≠ ⊥ := by rwa [tower,layer,twist_zero]
  obtain ⟨m,d⟩ : ∃ m, q+n = m+1 := ⟨q+n-1,by omega⟩
  rw [d] at r' ⊢
  exact (t.criterion u m).mp ((jumps z.right m).mpr r')

theorem Primitive.null_prime (u : Primitive a) (t : MarkedPair p (site (point e)) w)
    (j : StrictBound w) (c : Component w b) (k : 0 < Kdot b) (h : projection b = q • a) :
    q = 1 ∧ Kdot b = 1 ∧ b = a - canonical ∧ h0 w (a+a) = 2 := by
  have i := t.inj (sites_injective e)
  obtain ⟨l,s⟩ := u.parity t c k h (Int.toNat_of_nonneg k.le).symm
  have r := u.toNull.coefficient i c k h s j
  have y := u.toNull.canonical_bound i c h
  rw [Nat.even_iff] at l
  have d : Kdot b = 1 := by omega
  rw [projection,d,one_smul,r,one_smul] at h
  exact ⟨r,d,eq_sub_iff_add_eq.mpr h,s⟩

theorem Component.null_prime (t : MarkedPair p (site (point e)) w) (j : StrictBound w)
    (c : Component w b) (k : 0 < Kdot b) (h : norm (projection b) = 0) :
    Primitive (projection b) ∧ Kdot b = 1 ∧ b = projection b - canonical ∧
      h0 w (projection b + projection b) = 2 := by
  have m : Null (projection b) := ⟨(j.component c).1,h,orthogonal _⟩
  obtain ⟨a,u,q,l,z⟩ := m.generator
  have y : projection b = q.toNat • a := by
    rw [← natCast_zsmul,Int.toNat_of_nonneg l.le]
    exact z
  obtain ⟨r,k',s,d⟩ := u.null_prime t j c k y
  rw [r,one_smul] at y
  rw [y]
  exact ⟨u,k',s,d⟩

end
end EPI.Incidence.Coble
