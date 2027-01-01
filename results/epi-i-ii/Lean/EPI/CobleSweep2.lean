import EPI.CobleSweep

/-! Verify all admissible masks in [256, 384). -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

private theorem run256 : Sweep 256 272 := sweep (by decide +kernel)
private theorem run272 : Sweep 272 288 := sweep (by decide +kernel)
private theorem run288 : Sweep 288 304 := sweep (by decide +kernel)
private theorem run304 : Sweep 304 320 := sweep (by decide +kernel)
private theorem run320 : Sweep 320 336 := sweep (by decide +kernel)
private theorem run336 : Sweep 336 352 := sweep (by decide +kernel)
private theorem run352 : Sweep 352 368 := sweep (by decide +kernel)
private theorem run368 : Sweep 368 384 := sweep (by decide +kernel)

theorem segment2 : Sweep 256 384 :=
  (((run256.join run272).join (run288.join run304)).join ((run320.join run336).join (run352.join run368)))

end
end EPI.Incidence.Coble
