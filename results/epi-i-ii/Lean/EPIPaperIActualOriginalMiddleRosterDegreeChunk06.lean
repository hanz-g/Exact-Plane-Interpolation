import EPIPaperIActualOriginalMiddleRosterDegree
import EPI.MiddleData.J34416
import EPI.MiddleData.J34909
import EPI.MiddleData.J35402
import EPI.MiddleData.J35895
import EPI.MiddleData.J36326
import EPI.MiddleData.J36757
import EPI.MiddleData.J37189
import EPI.MiddleData.J37620
import EPI.MiddleData.J38052
import EPI.MiddleData.J38483
import EPI.MiddleData.J38914

/-! Extend the original checked literal J roster by only the scalar residual
plane-degree inequality. Every old rank certificate is reused by the
strict imported tactic; no rank or roster scan is replayed. -/
namespace EPI.Tail.Middle.One
noncomputable section
set_option autoImplicit false

set_option maxRecDepth 8192 in
theorem actual_middle_degree_chunk_34416 : ActualDegreeRoster 34416 39346 800 := by
  original_degree_roster (Done.add (Done.add (Done.add joint34416 joint34909) (Done.add joint35402 (Done.add joint35895 joint36326))) (Done.add (Done.add joint36757 (Done.add joint37189 joint37620)) (Done.add joint38052 (Done.add joint38483 joint38914))))

end
end EPI.Tail.Middle.One
