import M6CompactLocal
namespace PaperI.M6F17
private def fastCheck7 (i : Nat) : Bool := Compact.fastRow 7 i == hasseRows.getD (147+i) 0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem fastChecked7 : (List.range 21).all fastCheck7=true := by rfl
theorem site7 (j : Fin 21) : actualPackedRow (147+j.val)=hasseRows.getD (147+j.val) 0 := by
  have b := (List.all_eq_true (l := List.range 21) (p := fastCheck7)).mp fastChecked7 j.val (List.mem_range.mpr j.isLt)
  have eqv : Compact.fastRow 7 j.val = hasseRows.getD (147+j.val) 0 := beq_iff_eq.mp b
  exact (Compact.fastRow_exact (⟨7,by decide⟩ : Fin 10) j).symm.trans eqv
end PaperI.M6F17
