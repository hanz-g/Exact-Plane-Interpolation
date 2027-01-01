import EPIPaperIActualOriginalMiddleRosterDegree
import EPI.MiddleData.J19435
import EPI.MiddleData.J20298
import EPI.MiddleData.J21118
import EPI.MiddleData.J21919
import EPI.MiddleData.J22671
import EPI.MiddleData.J23410

/-! Extend the original checked literal J roster by only the scalar residual
plane-degree inequality. Every old rank certificate is reused by the
strict imported tactic; no rank or roster scan is replayed. -/
namespace EPI.Tail.Middle.One
noncomputable section
set_option autoImplicit false

set_option maxRecDepth 8192 in
theorem actual_middle_degree_chunk_19435 : ActualDegreeRoster 19435 24131 762 := by
  original_degree_roster (Done.add (Done.add joint19435 (Done.add joint20298 joint21118)) (Done.add joint21919 (Done.add joint22671 joint23410)))

end
end EPI.Tail.Middle.One
