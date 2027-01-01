import M6CompactLocal
namespace PaperI.M6F17
private def fastCheck1 (i : Nat) : Bool := Compact.fastRow 1 i == hasseRows.getD (21+i) 0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem fastChecked1 : (List.range 21).all fastCheck1=true := by rfl
theorem site1 (j : Fin 21) : actualPackedRow (21+j.val)=hasseRows.getD (21+j.val) 0 := by
  have b := (List.all_eq_true (l := List.range 21) (p := fastCheck1)).mp fastChecked1 j.val (List.mem_range.mpr j.isLt)
  have eqv : Compact.fastRow 1 j.val = hasseRows.getD (21+j.val) 0 := beq_iff_eq.mp b
  exact (Compact.fastRow_exact (⟨1,by decide⟩ : Fin 10) j).symm.trans eqv
end PaperI.M6F17
