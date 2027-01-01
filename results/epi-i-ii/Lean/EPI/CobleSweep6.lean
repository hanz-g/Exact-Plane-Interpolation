import EPI.CobleSweep

/-! Verify all admissible masks in [768, 896). -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

private theorem run768 : Sweep 768 784 := sweep (by decide +kernel)
private theorem run784 : Sweep 784 800 := sweep (by decide +kernel)
private theorem run800 : Sweep 800 816 := sweep (by decide +kernel)
private theorem run816 : Sweep 816 832 := sweep (by decide +kernel)
private theorem run832 : Sweep 832 848 := sweep (by decide +kernel)
private theorem run848 : Sweep 848 864 := sweep (by decide +kernel)
private theorem run864 : Sweep 864 880 := sweep (by decide +kernel)
private theorem run880 : Sweep 880 896 := sweep (by decide +kernel)

theorem segment6 : Sweep 768 896 :=
  (((run768.join run784).join (run800.join run816)).join ((run832.join run848).join (run864.join run880)))

end
end EPI.Incidence.Coble
