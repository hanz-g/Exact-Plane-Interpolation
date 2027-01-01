import EPIPaperIActualOriginalMiddleRosterDegree
import EPI.MiddleData.J44393
import EPI.MiddleData.J44762
import EPI.MiddleData.J45132
import EPI.MiddleData.J45502
import EPI.MiddleData.J45871
import EPI.MiddleData.J46241
import EPI.MiddleData.J46611
import EPI.MiddleData.J46981
import EPI.MiddleData.J47350
import EPI.MiddleData.J47720
import EPI.MiddleData.J48047
import EPI.MiddleData.J48355
import EPI.MiddleData.J48663
import EPI.MiddleData.J48971
import EPI.MiddleData.J49279

/-! Extend the original checked literal J roster by only the scalar residual
plane-degree inequality. Every old rank certificate is reused by the
strict imported tactic; no rank or roster scan is replayed. -/
namespace EPI.Tail.Middle.One
noncomputable section
set_option autoImplicit false

set_option maxRecDepth 8192 in
theorem actual_middle_degree_chunk_44393 : ActualDegreeRoster 44393 49587 843 := by
  original_degree_roster (Done.add (Done.add (Done.add joint44393 (Done.add joint44762 joint45132)) (Done.add (Done.add joint45502 joint45871) (Done.add joint46241 joint46611))) (Done.add (Done.add (Done.add joint46981 joint47350) (Done.add joint47720 joint48047)) (Done.add (Done.add joint48355 joint48663) (Done.add joint48971 joint49279))))

end
end EPI.Tail.Middle.One
