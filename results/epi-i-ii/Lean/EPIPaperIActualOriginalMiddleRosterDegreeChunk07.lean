import EPIPaperIActualOriginalMiddleRosterDegree
import EPI.MiddleData.J39346
import EPI.MiddleData.J39777
import EPI.MiddleData.J40208
import EPI.MiddleData.J40640
import EPI.MiddleData.J41065
import EPI.MiddleData.J41435
import EPI.MiddleData.J41804
import EPI.MiddleData.J42174
import EPI.MiddleData.J42544
import EPI.MiddleData.J42914
import EPI.MiddleData.J43283
import EPI.MiddleData.J43653
import EPI.MiddleData.J44023

/-! Extend the original checked literal J roster by only the scalar residual
plane-degree inequality. Every old rank certificate is reused by the
strict imported tactic; no rank or roster scan is replayed. -/
namespace EPI.Tail.Middle.One
noncomputable section
set_option autoImplicit false

set_option maxRecDepth 8192 in
theorem actual_middle_degree_chunk_39346 : ActualDegreeRoster 39346 44393 819 := by
  original_degree_roster (Done.add (Done.add (Done.add joint39346 (Done.add joint39777 joint40208)) (Done.add joint40640 (Done.add joint41065 joint41435))) (Done.add (Done.add joint41804 (Done.add joint42174 joint42544)) (Done.add (Done.add joint42914 joint43283) (Done.add joint43653 joint44023))))

end
end EPI.Tail.Middle.One
