import EPIPaperIActualOriginalMiddleRosterDegree
import EPI.MiddleData.J10093
import EPI.MiddleData.J11689
import EPI.MiddleData.J13094

/-! Extend the original checked literal J roster by only the scalar residual
plane-degree inequality. Every old rank certificate is reused by the
strict imported tactic; no rank or roster scan is replayed. -/
namespace EPI.Tail.Middle.One
noncomputable section
set_option autoImplicit false

set_option maxRecDepth 8192 in
theorem actual_middle_degree_chunk_10093 : ActualDegreeRoster 10093 14358 692 := by
  original_degree_roster (Done.add joint10093 (Done.add joint11689 joint13094))

end
end EPI.Tail.Middle.One
