import EPI.CobleSweep

/-! Verify all admissible masks in [0, 128). -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

private theorem run0 : Sweep 0 16 := sweep (by decide +kernel)
private theorem run16 : Sweep 16 32 := sweep (by decide +kernel)
private theorem run32 : Sweep 32 48 := sweep (by decide +kernel)
private theorem run48 : Sweep 48 64 := sweep (by decide +kernel)
private theorem run64 : Sweep 64 80 := sweep (by decide +kernel)
private theorem run80 : Sweep 80 96 := sweep (by decide +kernel)
private theorem run96 : Sweep 96 112 := sweep (by decide +kernel)
private theorem run112 : Sweep 112 128 := sweep (by decide +kernel)

theorem segment0 : Sweep 0 128 :=
  (((run0.join run16).join (run32.join run48)).join ((run64.join run80).join (run96.join run112)))

end
end EPI.Incidence.Coble
