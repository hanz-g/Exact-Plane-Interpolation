import EPI.CobleSweep

/-! Verify all admissible masks in [512, 640). -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

private theorem run512 : Sweep 512 528 := sweep (by decide +kernel)
private theorem run528 : Sweep 528 544 := sweep (by decide +kernel)
private theorem run544 : Sweep 544 560 := sweep (by decide +kernel)
private theorem run560 : Sweep 560 576 := sweep (by decide +kernel)
private theorem run576 : Sweep 576 592 := sweep (by decide +kernel)
private theorem run592 : Sweep 592 608 := sweep (by decide +kernel)
private theorem run608 : Sweep 608 624 := sweep (by decide +kernel)
private theorem run624 : Sweep 624 640 := sweep (by decide +kernel)

theorem segment4 : Sweep 512 640 :=
  (((run512.join run528).join (run544.join run560)).join ((run576.join run592).join (run608.join run624)))

end
end EPI.Incidence.Coble
