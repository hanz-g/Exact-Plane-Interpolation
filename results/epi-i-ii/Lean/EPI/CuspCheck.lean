import EPI.CuspArithmetic

/-! Part I, Lemma 4.2. Kernel reduction of the 53 unit pivots of the 55 by 55 block, retaining both digits of the final two rows. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

theorem verified : check 53 (sample.map raw) = true := by decide +kernel

end
end EPI.Incidence.Coble.Cusp
