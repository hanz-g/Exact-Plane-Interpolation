import M6CompactLocal
namespace PaperI.M6F17
private def fastCheck3 (i : Nat) : Bool := Compact.fastRow 3 i == hasseRows.getD (63+i) 0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem fastChecked3 : (List.range 21).all fastCheck3=true := by rfl
theorem site3 (j : Fin 21) : actualPackedRow (63+j.val)=hasseRows.getD (63+j.val) 0 := by
  have b := (List.all_eq_true (l := List.range 21) (p := fastCheck3)).mp fastChecked3 j.val (List.mem_range.mpr j.isLt)
  have eqv : Compact.fastRow 3 j.val = hasseRows.getD (63+j.val) 0 := beq_iff_eq.mp b
  exact (Compact.fastRow_exact (⟨3,by decide⟩ : Fin 10) j).symm.trans eqv
end PaperI.M6F17
