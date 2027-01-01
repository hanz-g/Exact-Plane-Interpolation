import M6CompactLocal
namespace PaperI.M6F17
private def fastCheck6 (i : Nat) : Bool := Compact.fastRow 6 i == hasseRows.getD (126+i) 0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem fastChecked6 : (List.range 21).all fastCheck6=true := by rfl
theorem site6 (j : Fin 21) : actualPackedRow (126+j.val)=hasseRows.getD (126+j.val) 0 := by
  have b := (List.all_eq_true (l := List.range 21) (p := fastCheck6)).mp fastChecked6 j.val (List.mem_range.mpr j.isLt)
  have eqv : Compact.fastRow 6 j.val = hasseRows.getD (126+j.val) 0 := beq_iff_eq.mp b
  exact (Compact.fastRow_exact (⟨6,by decide⟩ : Fin 10) j).symm.trans eqv
end PaperI.M6F17
