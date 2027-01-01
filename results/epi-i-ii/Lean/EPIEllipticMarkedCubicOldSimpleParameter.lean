import EPIEllipticMarkedCubicIndependenceOfOldJets

/-! The same cubic vanishing proves simplicity of the bridge equation on both old charts and forces both points to lie on the old component. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R]
variable {u x y : R}
variable (p : OldJets (K := K) u x y)

theorem OldJets.horizontal (i : Bool) : endTerm p.X i ≠ 0 := by
  have h := middle_ne (p.read false).1.1 (p.read true).1.1 p.nonzero p.unit p.zero
  cases i
  · exact h.1
  · exact h.2

theorem OldJets.simple (i : Bool) : (p.j i u).snd ≠ 0 := by
  obtain ⟨a,e,_⟩ := p.compare i
  obtain ⟨_,d⟩ := old_jet_read _ (p.vanishes i) a e
  intro g
  apply p.horizontal i
  rw [d,g,mul_zero,zero_mul]

theorem OldJets.on_old {t : R} (i : Bool) (h : p.j i (u*t) = 0) :
    p.endMap i t = 0 := by
  have k := congrArg TrivSqZeroExt.snd h
  have a : (p.j i u).fst = 0 := p.vanishes i
  rw [map_mul,DualNumber.snd_mul,a,zero_mul,zero_add,TrivSqZeroExt.snd_zero] at k
  exact (mul_eq_zero.mp k).resolve_left (p.simple i)

end
end EPI.Elliptic.MarkedCubic
