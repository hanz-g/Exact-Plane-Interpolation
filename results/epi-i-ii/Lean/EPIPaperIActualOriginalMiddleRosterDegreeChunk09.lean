import EPIPaperIActualOriginalMiddleRosterDegree
import EPI.MiddleData.J49587
import EPI.MiddleData.J49895
import EPI.MiddleData.J50204
import EPI.MiddleData.J50512
import EPI.MiddleData.J50820
import EPI.MiddleData.J51128
import EPI.MiddleData.J51436
import EPI.MiddleData.J51744
import EPI.MiddleData.J52052
import EPI.MiddleData.J52360
import EPI.MiddleData.J52668
import EPI.MiddleData.J52977
import EPI.MiddleData.J53285
import EPI.MiddleData.J53593
import EPI.MiddleData.J53901
import EPI.MiddleData.J54209
import EPI.MiddleData.J54517

/-! Extend the original checked literal J roster by only the scalar residual
plane-degree inequality. Every old rank certificate is reused by the
strict imported tactic; no rank or roster scan is replayed. -/
namespace EPI.Tail.Middle.One
noncomputable section
set_option autoImplicit false

set_option maxRecDepth 8192 in
theorem actual_middle_degree_chunk_49587 : ActualDegreeRoster 49587 54825 850 := by
  original_degree_roster (Done.add (Done.add (Done.add (Done.add joint49587 joint49895) (Done.add joint50204 joint50512)) (Done.add (Done.add joint50820 joint51128) (Done.add joint51436 joint51744))) (Done.add (Done.add (Done.add joint52052 joint52360) (Done.add joint52668 joint52977)) (Done.add (Done.add joint53285 joint53593) (Done.add joint53901 (Done.add joint54209 joint54517)))))

end
end EPI.Tail.Middle.One
