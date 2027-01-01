import M6CompactLocal
namespace PaperI.M6F17
private def fastCheck5 (i : Nat) : Bool := Compact.fastRow 5 i == hasseRows.getD (105+i) 0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem fastChecked5 : (List.range 21).all fastCheck5=true := by rfl
theorem site5 (j : Fin 21) : actualPackedRow (105+j.val)=hasseRows.getD (105+j.val) 0 := by
  have b := (List.all_eq_true (l := List.range 21) (p := fastCheck5)).mp fastChecked5 j.val (List.mem_range.mpr j.isLt)
  have eqv : Compact.fastRow 5 j.val = hasseRows.getD (105+j.val) 0 := beq_iff_eq.mp b
  exact (Compact.fastRow_exact (⟨5,by decide⟩ : Fin 10) j).symm.trans eqv
end PaperI.M6F17
