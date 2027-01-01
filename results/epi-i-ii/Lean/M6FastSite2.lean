import M6CompactLocal
namespace PaperI.M6F17
private def fastCheck2 (i : Nat) : Bool := Compact.fastRow 2 i == hasseRows.getD (42+i) 0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem fastChecked2 : (List.range 21).all fastCheck2=true := by rfl
theorem site2 (j : Fin 21) : actualPackedRow (42+j.val)=hasseRows.getD (42+j.val) 0 := by
  have b := (List.all_eq_true (l := List.range 21) (p := fastCheck2)).mp fastChecked2 j.val (List.mem_range.mpr j.isLt)
  have eqv : Compact.fastRow 2 j.val = hasseRows.getD (42+j.val) 0 := beq_iff_eq.mp b
  exact (Compact.fastRow_exact (⟨2,by decide⟩ : Fin 10) j).symm.trans eqv
end PaperI.M6F17
