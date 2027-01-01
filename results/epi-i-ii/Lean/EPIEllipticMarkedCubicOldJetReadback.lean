import EPIEllipticMarkedCubicCubicEndJet

/-! Recover the vanishing and the unnormalized first derivatives at a contact. Neither the frame nor the transverse derivative is required to be a unit here. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R]

def oldEndMap (j : R →+* DualNumber K) : R →+* K :=
  (TrivSqZeroExt.fstHom K K K).toRingHom.comp j

theorem old_jet_read {p : BinaryForm K 3} {b : Bool}
    (j : R →+* DualNumber K) {u x : R} (h : oldEndMap j u = 0)
    (a : DualNumber K) (e : oldJet p b = a * j (u*x)) :
    atEnd p b = 0 ∧ endTerm p b = a.fst * (j u).snd * oldEndMap j x := by
  change (j u).fst = 0 at h
  change _ ∧ _ = _ * (j x).fst
  obtain ⟨l,r⟩ := read_jet p b
  rw [← l,← r,e,map_mul]
  simp only [TrivSqZeroExt.fst_mul,DualNumber.snd_mul,h,zero_mul,mul_zero,
    zero_add,add_zero,mul_assoc,and_self]

end
end EPI.Elliptic.MarkedCubic
