import EPI.IncidenceFinite

/-! Verify every entry of the triangular factorization of the actual diagonal difference matrix. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

namespace Marked

set_option maxHeartbeats 12000000
set_option maxRecDepth 40000

theorem factor : lower * upper = (jac start).submatrix perm id := by
  apply rowTest_ok
  intro i
  fin_cases i <;> as_aux_lemma => decide +kernel

end Marked

end
end EPI.Incidence
