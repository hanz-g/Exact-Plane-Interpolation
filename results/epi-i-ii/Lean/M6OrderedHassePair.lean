import PartIIntegerHasseMinor
namespace PaperOneOrderedPair
open PaperOneIntegerMinor
/-- One indexing rule for *both* homogeneous columns and derivative rows. -/
def pairCol {D : ℕ} (q : ℕ×ℕ) (h : q.1+q.2 < D) : Cols D :=
  ⟨⟨q.1+q.2,h⟩,⟨q.1,by dsimp;omega⟩⟩
theorem expX {D : ℕ} (q : ℕ×ℕ) (h : q.1+q.2<D) : (pairCol q h).2.val=q.1 := rfl
theorem expY {D : ℕ} (q : ℕ×ℕ) (h : q.1+q.2<D) : (pairCol q h).2.rev.val=q.2 := by
  change q.1+q.2+1-(q.1+1)=q.2
  omega
/-- Universal entry identity; no point count, characteristic, trial radius or total degree is frozen. -/
theorem integerEntry {ι : Type*} (z : ι → ℤ×ℤ) (n : ι → ℕ) (D : ℕ) (i : ι)
    (jet mon : ℕ×ℕ) (hj : jet.1+jet.2<n i) (hm : mon.1+mon.2<D) :
    integral z n D ⟨i,pairCol jet hj⟩ (pairCol mon hm) =
      idigit (z i).1 mon.1 jet.1 * idigit (z i).2 mon.2 jet.2 := by
  simp only [integral,expX,expY]
end PaperOneOrderedPair
