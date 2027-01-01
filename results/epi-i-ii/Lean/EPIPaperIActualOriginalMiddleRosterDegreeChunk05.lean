import EPIPaperIActualOriginalMiddleRosterDegree
import EPI.MiddleData.J29184
import EPI.MiddleData.J29739
import EPI.MiddleData.J30293
import EPI.MiddleData.J30848
import EPI.MiddleData.J31402
import EPI.MiddleData.J31951
import EPI.MiddleData.J32444
import EPI.MiddleData.J32937
import EPI.MiddleData.J33430
import EPI.MiddleData.J33923

/-! Extend the original checked literal J roster by only the scalar residual
plane-degree inequality. Every old rank certificate is reused by the
strict imported tactic; no rank or roster scan is replayed. -/
namespace EPI.Tail.Middle.One
noncomputable section
set_option autoImplicit false

set_option maxRecDepth 8192 in
theorem actual_middle_degree_chunk_29184 : ActualDegreeRoster 29184 34416 849 := by
  original_degree_roster (Done.add (Done.add (Done.add joint29184 joint29739) (Done.add joint30293 (Done.add joint30848 joint31402))) (Done.add (Done.add joint31951 joint32444) (Done.add joint32937 (Done.add joint33430 joint33923))))

end
end EPI.Tail.Middle.One
