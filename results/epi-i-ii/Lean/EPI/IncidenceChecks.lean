import EPI.IncidenceOpen

/-! Checks of the twenty-two distinct parameters, line contacts and nonzero tangent determinants over the residue field. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

namespace Marked

set_option maxHeartbeats 3000000
set_option maxRecDepth 25000

variable {K : Type*} [Field K]

theorem opens (e : FieldOfDefinition →+* K) : Open (point e) := by
  constructor
  · exact persists e (by decide +kernel)
  · exact persists e (by decide +kernel)
  · exact unary e t (by decide +kernel)
  · exact unary e (fun i => t i * t i - 2) (by decide +kernel)
  · have d := binary e (fun i j => t i - t j) (by decide +kernel)
    intro i j a
    by_contra u
    exact d i j u (sub_eq_zero.mpr a)
  · exact unary e (fun i => Z (anchor i)) (by decide +kernel)
  · exact unary e (fun i => derivY (anchor i)) (by decide +kernel)
  · exact binary e (fun i j => lineWedge (anchor i) (anchor j)) (by decide +kernel)
  · have a := unary e (fun i => Y (left i)) (by decide +kernel)
    have b := unary e (fun i => Y (right i)) (by decide +kernel)
    exact fun i => ⟨a i,b i⟩
  · exact binary e (fun i j => det X (left i) (left j)) (by decide +kernel)
  · exact unary e (fun i => tangent (left i) (right i)) (by decide +kernel)

theorem marked_open [CharZero K] [IsAlgClosed K] : Open (marked K) :=
  opens (embed K)

end Marked

end
end EPI.Incidence
