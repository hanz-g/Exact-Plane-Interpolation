import EPIPaperIActualOriginalMiddleRosterDegree
import EPI.MiddleData.J14358
import EPI.MiddleData.J15504
import EPI.MiddleData.J16576
import EPI.MiddleData.J17580
import EPI.MiddleData.J18529

/-! Extend the original checked literal J roster by only the scalar residual
plane-degree inequality. Every old rank certificate is reused by the
strict imported tactic; no rank or roster scan is replayed. -/
namespace EPI.Tail.Middle.One
noncomputable section
set_option autoImplicit false

set_option maxRecDepth 8192 in
theorem actual_middle_degree_chunk_14358 : ActualDegreeRoster 14358 19435 824 := by
  original_degree_roster (Done.add (Done.add joint14358 joint15504) (Done.add joint16576 (Done.add joint17580 joint18529)))

end
end EPI.Tail.Middle.One
