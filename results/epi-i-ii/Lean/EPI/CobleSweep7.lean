import EPI.CobleSweep

/-! Verify all admissible masks in [896, 1024). -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

private theorem run896 : Sweep 896 904 := sweep (by decide +kernel)
private theorem run904 : Sweep 904 912 := sweep (by decide +kernel)
private theorem run912 : Sweep 912 920 := sweep (by decide +kernel)
private theorem run920 : Sweep 920 928 := sweep (by decide +kernel)
private theorem run928 : Sweep 928 936 := sweep (by decide +kernel)
private theorem run936 : Sweep 936 944 := sweep (by decide +kernel)
private theorem run944 : Sweep 944 952 := sweep (by decide +kernel)
private theorem run952 : Sweep 952 960 := sweep (by decide +kernel)
private theorem run960 : Sweep 960 968 := sweep (by decide +kernel)
private theorem run968 : Sweep 968 976 := sweep (by decide +kernel)
private theorem run976 : Sweep 976 984 := sweep (by decide +kernel)
private theorem run984 : Sweep 984 992 := sweep (by decide +kernel)
private theorem run992 : Sweep 992 1000 := sweep (by decide +kernel)
private theorem run1000 : Sweep 1000 1008 := sweep (by decide +kernel)
private theorem run1008 : Sweep 1008 1016 := sweep (by decide +kernel)
private theorem run1016 : Sweep 1016 1024 := sweep (by decide +kernel)

theorem segment7 : Sweep 896 1024 :=
  ((((run896.join run904).join (run912.join run920)).join ((run928.join run936).join (run944.join run952))).join (((run960.join run968).join (run976.join run984)).join ((run992.join run1000).join (run1008.join run1016))))

end
end EPI.Incidence.Coble
