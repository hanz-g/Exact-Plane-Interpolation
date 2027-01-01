import EPIEllipticMarkedCubicOldOriginSeparation

/-! Specialize both centered cubic sections to each length-two end. A common factor may vary between charts and may itself have a nonconstant first jet. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R]
variable {u x y : R}

structure OldJets (u x y : R) where
  X : BinaryForm K 3
  Y : BinaryForm K 3
  origin : K
  unit : origin ≠ 0
  nonzero : X ≠ 0
  zero : value X origin 1 = 0
  basefree : value Y origin 1 ≠ 0
  j : Bool → R →+* DualNumber K
  vanishes : ∀ i, oldEndMap (j i) u = 0
  compare : ∀ i, ∃ a : DualNumber K,
    oldJet X i = a * j i (u*x) ∧ oldJet Y i = a * j i (u*y)

variable (p : OldJets (K := K) u x y)

def OldJets.endMap (i : Bool) := oldEndMap (p.j i)

theorem OldJets.read (i : Bool) :
    (atEnd p.X i = 0 ∧ atEnd p.Y i = 0) ∧
      ∃ a : K, endTerm p.X i = a * p.endMap i x ∧ endTerm p.Y i = a * p.endMap i y := by
  obtain ⟨a,e,f⟩ := p.compare i
  obtain ⟨o₁,d⟩ := old_jet_read _ (p.vanishes i) a e
  obtain ⟨o₂,l⟩ := old_jet_read _ (p.vanishes i) a f
  exact ⟨⟨o₁,o₂⟩,_,d,l⟩

theorem OldJets.independent :
    endTerm p.X false * endTerm p.Y true ≠ endTerm p.X true * endTerm p.Y false :=
  old_distinct (p.read false).1 (p.read true).1 p.nonzero p.unit p.zero p.basefree

end
end EPI.Elliptic.MarkedCubic
