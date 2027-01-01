import EPI.CobleSweep

/-! Verify all admissible masks in [128, 256). -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

private theorem run128 : Sweep 128 144 := sweep (by decide +kernel)
private theorem run144 : Sweep 144 160 := sweep (by decide +kernel)
private theorem run160 : Sweep 160 176 := sweep (by decide +kernel)
private theorem run176 : Sweep 176 192 := sweep (by decide +kernel)
private theorem run192 : Sweep 192 208 := sweep (by decide +kernel)
private theorem run208 : Sweep 208 224 := sweep (by decide +kernel)
private theorem run224 : Sweep 224 240 := sweep (by decide +kernel)
private theorem run240 : Sweep 240 256 := sweep (by decide +kernel)

theorem segment1 : Sweep 128 256 :=
  (((run128.join run144).join (run160.join run176)).join ((run192.join run208).join (run224.join run240)))

end
end EPI.Incidence.Coble
