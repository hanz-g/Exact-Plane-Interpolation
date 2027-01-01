import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace PlanarI.V04.PointJet
open scoped BigOperators

/-- Signed plane multiplicities are clipped at zero when counting Taylor conditions. -/
def clippedJetCount (c : Fin 10 → ℤ) : ℕ :=
  ∑ i : Fin 10, Nat.choose ((c i).toNat+1) 2

/-- Elementary finite-dimensional rank lower bound after clipping.
The matrix can be any collection of linear jet constraints with the indicated
row count; there is no independence assumption, nor any assertion about H⁰
of a scheme or a blow-up. -/
theorem clipped_jet_kernel_dimension {F : Type*} [Field F]
    (d : ℕ) (c : Fin 10 → ℤ)
    (J : (Fin (Nat.choose (d+2) 2) → F) →ₗ[F] (Fin (clippedJetCount c) → F)) :
    Nat.choose (d+2) 2 ≤ Module.finrank F (LinearMap.ker J) + clippedJetCount c := by
  have h := J.finrank_range_add_finrank_ker
  have hle := Submodule.finrank_le (LinearMap.range J)
  rw [Module.finrank_fin_fun] at h hle
  omega

end PlanarI.V04.PointJet
