import EPIPaperICommonLinePredecessor

/-! The top image has dimension equal to the difference of consecutive W dimensions, even away from a zero predecessor. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {D V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {Z : X.Opens}

open EPI.ActualNormalConnecting
variable {K : Type u} [Field K] [X.Over (Spec (CommRingCat.of K))]
variable {N : X.Modules} (C : Realized K N)
attribute [local instance] overClosed
attribute [local instance] row_coherent
variable (R : C.rows) (J : X.IdealSheafData) (L : InvertibleSheaf X) (q p a c m : ℕ)



variable [IsProper (C.ideal.subscheme ↘ Spec (.of K))]

theorem finite_B : Module.Finite K (Bspace C R J L q p a c m) := by
  have := finite_W C R J L q p a c m
  exact Module.Finite.range (projection C R J L q p a c m)

theorem dim_B : Module.finrank K (Bspace C R J L q p a c (m+1)) +
      Module.finrank K (Wspace C R J L q p a c m) =
      Module.finrank K (Wspace C R J L q p a c (m+1)) := by
  have := finite_W C R J L q p a c (m+1)
  have t := (projection C R J L q p a c (m+1)).finrank_range_add_finrank_ker
  rw [← previous_range,LinearMap.finrank_range_of_inj (previous_injective C R J L q p a c m)] at t
  exact t

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
