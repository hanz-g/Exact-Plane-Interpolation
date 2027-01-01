import EPIPaperIActualOriginalMiddleRosterDegree
import EPI.MiddleData.J24131
import EPI.MiddleData.J24809
import EPI.MiddleData.J25487
import EPI.MiddleData.J26158
import EPI.MiddleData.J26775
import EPI.MiddleData.J27391
import EPI.MiddleData.J28007
import EPI.MiddleData.J28623

/-! Extend the original checked literal J roster by only the scalar residual
plane-degree inequality. Every old rank certificate is reused by the
strict imported tactic; no rank or roster scan is replayed. -/
namespace EPI.Tail.Middle.One
noncomputable section
set_option autoImplicit false

set_option maxRecDepth 8192 in
theorem actual_middle_degree_chunk_24131 : ActualDegreeRoster 24131 29184 820 := by
  original_degree_roster (Done.add (Done.add (Done.add joint24131 joint24809) (Done.add joint25487 joint26158)) (Done.add (Done.add joint26775 joint27391) (Done.add joint28007 joint28623)))

end
end EPI.Tail.Middle.One
