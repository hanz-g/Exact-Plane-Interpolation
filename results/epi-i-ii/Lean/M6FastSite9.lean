import M6CompactLocal
namespace PaperI.M6F17
private def fastCheck9 (i : Nat) : Bool := Compact.fastRow 9 i == hasseRows.getD (189+i) 0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem fastChecked9 : (List.range 20).all fastCheck9=true := by rfl
theorem site9 (j : Fin 21) : actualPackedRow (189+j.val)=hasseRows.getD (189+j.val) 0 := by
  by_cases hj : j.val<20
  · have b := (List.all_eq_true (l := List.range 20) (p := fastCheck9)).mp fastChecked9 j.val (List.mem_range.mpr hj)
    have eqv : Compact.fastRow 9 j.val = hasseRows.getD (189+j.val) 0 := beq_iff_eq.mp b
    exact (Compact.fastRow_exact (⟨9,by decide⟩ : Fin 10) j).symm.trans eqv
  · have e : 189+j.val=209 := by have := j.isLt; omega
    simpa only [e] using actualStoredRow209
end PaperI.M6F17
