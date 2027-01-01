import EPI.CobleSweep

/-! Verify all admissible masks in [384, 512). -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

private theorem run384 : Sweep 384 400 := sweep (by decide +kernel)
private theorem run400 : Sweep 400 416 := sweep (by decide +kernel)
private theorem run416 : Sweep 416 432 := sweep (by decide +kernel)
private theorem run432 : Sweep 432 448 := sweep (by decide +kernel)
private theorem run448 : Sweep 448 464 := sweep (by decide +kernel)
private theorem run464 : Sweep 464 480 := sweep (by decide +kernel)
private theorem run480 : Sweep 480 496 := sweep (by decide +kernel)
private theorem run496 : Sweep 496 512 := sweep (by decide +kernel)

theorem segment3 : Sweep 384 512 :=
  (((run384.join run400).join (run416.join run432)).join ((run448.join run464).join (run480.join run496)))

end
end EPI.Incidence.Coble
