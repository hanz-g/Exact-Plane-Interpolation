import EPIEllipticMarkedCubicLinksAtOldOrigin

/-! The two first derivatives cannot die under restriction. The two affine contact vectors are therefore independent without any prescribed choices of frames. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R]
variable {u x y : R}
variable (p : OldJets (K := K) u x y)

theorem OldJets.distinct :
    p.endMap false x * p.endMap true y ≠ p.endMap true x * p.endMap false y := by
  obtain ⟨a,h,l⟩ := (p.read false).2
  obtain ⟨b,g,k⟩ := (p.read true).2
  intro e
  apply p.independent
  rw [h,l,g,k]
  linear_combination a*b*e

theorem OldJets.direction (i : Bool) :
    ∃ a : K, a ≠ 0 ∧ endTerm p.X i = a * p.endMap i x ∧
      endTerm p.Y i = a * p.endMap i y := by
  obtain ⟨a,h,l⟩ := (p.read i).2
  refine ⟨a,?_,h,l⟩
  rintro rfl
  rw [zero_mul] at h l
  apply p.independent
  cases i <;> rw [h,l] <;> ring

end
end EPI.Elliptic.MarkedCubic
