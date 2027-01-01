import M6OriginDerivativeRows
import M6FastSite1
import M6FastSite2
import M6FastSite3
import M6FastSite4
import M6FastSite5
import M6FastSite6
import M6FastSite7
import M6FastSite8
import M6FastSite9

namespace PaperI.M6F17
private theorem allSites (s : Fin 10) (j : Fin 21) :
  actualPackedRow (21*s.val+j.val) = hasseRows.getD (21*s.val+j.val) 0 := by
  obtain ⟨k,hk⟩ := s
  have cases_k : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by omega
  rcases cases_k with h | h | h | h | h | h | h | h | h | h <;> subst k
  · exact Origin.site0 j
  · exact site1 j
  · exact site2 j
  · exact site3 j
  · exact site4 j
  · exact site5 j
  · exact site6 j
  · exact site7 j
  · exact site8 j
  · exact site9 j

theorem originalWords (r : Fin 210) : actualPackedRow r.val = hasseRows.getD r.val 0 := by
  let s : Fin 10 := ⟨r.val/21,by have := r.isLt; omega⟩
  let j : Fin 21 := ⟨r.val%21,Nat.mod_lt _ (by decide)⟩
  have e : 21*(r.val/21)+r.val%21=r.val := by omega
  simpa only [s,j,e] using allSites s j
end PaperI.M6F17
