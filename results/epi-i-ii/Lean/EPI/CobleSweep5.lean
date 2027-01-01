import EPI.CobleSweep

/-! Verify all admissible masks in [640, 768). -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

private theorem run640 : Sweep 640 656 := sweep (by decide +kernel)
private theorem run656 : Sweep 656 672 := sweep (by decide +kernel)
private theorem run672 : Sweep 672 688 := sweep (by decide +kernel)
private theorem run688 : Sweep 688 704 := sweep (by decide +kernel)
private theorem run704 : Sweep 704 720 := sweep (by decide +kernel)
private theorem run720 : Sweep 720 736 := sweep (by decide +kernel)
private theorem run736 : Sweep 736 752 := sweep (by decide +kernel)
private theorem run752 : Sweep 752 768 := sweep (by decide +kernel)

theorem segment5 : Sweep 640 768 :=
  (((run640.join run656).join (run672.join run688)).join ((run704.join run720).join (run736.join run752)))

end
end EPI.Incidence.Coble
