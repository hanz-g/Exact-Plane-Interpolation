import EPIReadStrictPolynomial
import EPI.MarkedSliceMatrix

/-! An actual linear identification with the Hasse matrix kernel over
any commutative ring, natural on the polynomial side. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open ProjectiveMarks BlowCenter BlowBase AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Bridge Seam Transverse EPI.Incidence.Coble.Normal Smoothing MarkedSlice
open MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R] {W : Ten → Fin 2 → R} {b : Ten → R × R}

attribute [local instance] over
variable (d : Separated (coordinates b)) (a : Div)

def columnOf : Γ(strict b a,⊤) →ₗ[R] (CoeffCol a → R) where
  toFun s := Seam.pack _ (polynomial d a s).val
  map_add' s t := by
    funext i
    rw [map_add]
    rfl
  map_smul' c s := by
    funext i
    rw [_root_.map_smul]
    rfl

theorem unpack_columnOf (s : Γ(strict b a,⊤)) :
    Seam.unpack (columnOf d a s) = (polynomial d a s).val :=
  Seam.unpack_pack (.inr (Nat.lt_succ_of_le
    ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp (polynomial d a s).property)))

theorem columnOf_mem (s : Γ(strict b a,⊤)) : columnOf d a s ∈ LinearMap.ker (jetRows a b) := by
  change Smoothing.tests a b (Seam.unpack (columnOf d a s)) = 0
  rw [unpack_columnOf]
  exact polynomial_tests d a s

def kernelEquiv : Γ(strict b a,⊤) ≃ₗ[R] LinearMap.ker (jetRows a b) :=
  LinearEquiv.ofBijective ((columnOf d a).codRestrict _ (columnOf_mem d a)) (by
    constructor
    · intro s t e
      have h : columnOf d a s = columnOf d a t := congrArg Subtype.val e
      apply polynomial_inj d a
      exact Subtype.ext ((unpack_columnOf d a s).symm.trans
        ((congrArg Seam.unpack h).trans (unpack_columnOf d a t)))
    · rintro ⟨z,hz⟩
      obtain ⟨s,h⟩ := polynomial_onto d a
        ⟨Seam.unpack z,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (unpack_le z)⟩ hz
      refine ⟨s,Subtype.ext ?_⟩
      change Seam.pack _ (polynomial d a s).val = z
      rw [h]
      exact Seam.pack_unpack z)

end
end EPI.Incidence.Coble.Hartogs
