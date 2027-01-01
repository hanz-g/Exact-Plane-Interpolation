import EPIPaperIActualOriginalMiddleRosterDegree
import EPI.MiddleData.J54825
import EPI.MiddleData.J55133
import EPI.MiddleData.J55442
import EPI.MiddleData.J55750
import EPI.MiddleData.J56058
import EPI.MiddleData.J56366
import EPI.MiddleData.J56674
import EPI.MiddleData.J56982
import EPI.MiddleData.J57290
import EPI.MiddleData.J57561
import EPI.MiddleData.J57808
import EPI.MiddleData.J58054
import EPI.MiddleData.J58301
import EPI.MiddleData.J58547
import EPI.MiddleData.J58794
import EPI.MiddleData.J59040
import EPI.MiddleData.J59287
import EPI.MiddleData.J59533
import EPI.MiddleData.J59780

/-! Extend the original checked literal J roster by only the scalar residual
plane-degree inequality. Every old rank certificate is reused by the
strict imported tactic; no rank or roster scan is replayed. -/
namespace EPI.Tail.Middle.One
noncomputable section
set_option autoImplicit false

set_option maxRecDepth 8192 in
theorem actual_middle_degree_chunk_54825 : ActualDegreeRoster 54825 60000 840 := by
  original_degree_roster (Done.add (Done.add (Done.add (Done.add joint54825 joint55133) (Done.add joint55442 joint55750)) (Done.add (Done.add joint56058 joint56366) (Done.add joint56674 (Done.add joint56982 joint57290)))) (Done.add (Done.add (Done.add joint57561 joint57808) (Done.add joint58054 (Done.add joint58301 joint58547))) (Done.add (Done.add joint58794 joint59040) (Done.add joint59287 (Done.add joint59533 joint59780)))))

end
end EPI.Tail.Middle.One
