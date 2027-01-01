import EPI.TorsionNormalizeColumn

/-! Solving all right hand sides after adjoining one column in codimension one, with coefficients compatible in both fibers. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]
open Matrix EPIShared.MarkedRankOpen
variable {p : Place S K L} {ι τ : Type*} [Fintype ι] [Fintype τ]
    {A : Matrix τ ι K} {B : Matrix τ ι L}

variable {u z : τ → K} {v y : τ → L}

theorem Entries.complete (h : Entries p A B) (q : Function.Injective A.mulVec)
    (d : Fintype.card ι + 1 = Fintype.card τ) (n : u ∉ LinearMap.range A.mulVecLin)
    (w : ∀ i, Related p (u i) (v i)) (t : ∀ i, Related p (z i) (y i)) :
    ∃ (a : K) (b : L) (c : ι → K) (e : ι → L), Related p a b ∧
      (∀ i, Related p (c i) (e i)) ∧
      a • u + A.mulVec c = z ∧ b • v + B.mulVec e = y := by
  have m := h.append w
  have i := append_injective q n
  have k := m.injective i
  have l : finrank L (Option ι → L) = finrank L (τ → L) := by
    rw [finrank_pi,finrank_pi,Fintype.card_option,d]
  obtain ⟨f,r⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=(appendColumn B v).mulVecLin) l).mp k y
  rw [mulVecLin_apply] at r
  obtain ⟨g,o,j⟩ := m.coordinates i t f r
  rw [append_apply] at o r
  exact ⟨g none,f none,fun i => g (some i),fun i => f (some i),j none,fun i => j (some i),o,r⟩

end
end EPI.Incidence.Coble.Torsion
