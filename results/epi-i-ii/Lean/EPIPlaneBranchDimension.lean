import EPIPlaneBranchGenerators

/-! The kernel of a plane presentation contains a nonzero element, even after extending scalars. -/
namespace EPI.Incidence.Coble.SmoothingWithArcs
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
universe u
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.SmoothFiber EPI.Incidence.Coble.NormalBase
open EPI.Incidence.Coble.ParameterOpen EPI.Incidence.Coble.CommonOpen
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Crossing EPI.Incidence.Coble.CenterMeet
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Coble.IntegralSpecialization EPI.Incidence.Coble.Cusp
open EPIShared.ActualAtSitesMatrix BiranII Module
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K]

open TwoWeights ShortContact

open CentralJets EPI.Directional

open EPI.ActualNormalConnecting Transverse

open AlgebraicGeometry.Scheme.Modules
open EPI.PolynomialJet
open BiranII.NativeStandardProjectivePlaneIntegral

open TangentBase (ConormalPair conormal_pair)

open Germ
open EPI.Mixed Filter Topology


open EPI.Elliptic
open scoped TensorProduct
variable {v : Ten → K × K} {f s : Bin K}
variable {Y : Actual v slow s} {D : Div} {P : Powers} {z : ℚ}

open EPIPaperI.ActualInitialWeightIdeals PowerSeries
variable {n o i j : ℕ} {S : Type u} [Field S]

variable [Algebra K S]

theorem cancel_step (d : WithBot ℕ∞) (p : d + 1 ≤ 1 + 1) : d ≤ 1 := by
  cases d with
  | bot => exact bot_le
  | coe n =>
    rw [← WithBot.coe_one,← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_le_coe] at p
    rw [← WithBot.coe_one,WithBot.coe_le_coe]
    exact (ENat.add_le_add_iff_right (by simp)).mp p

theorem plane_dimension (S : Type u) [Field S] [Algebra K S] (p : s ≠ 0) :
    Ring.KrullDimLE 1 (S ⊗[K] Coord s) := by
  have w : MvPolynomial.map (algebraMap K S) s ≠ 0 := by
    exact (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap K S).injective)).mpr p
  have h : ringKrullDim (S ⊗[K] Coord s) + 1 ≤ ringKrullDim (Bin S) := by
    apply ringKrullDim_succ_le_of_surjective (R:=Bin S) (S:=S ⊗[K] Coord s)
      (planeMap S s).toRingHom _ (mem_nonZeroDivisors_of_ne_zero w)
    · exact planeMap_relation S s
    · exact planeMap_surjective S s
  have e : ringKrullDim (Bin S) = 1 + 1 := by
    change ringKrullDim (MvPolynomial (Fin 2) S) = _
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field,zero_add,Nat.card_eq_fintype_card,Fintype.card_fin]
    norm_num
  rw [Ring.krullDimLE_iff,Nat.cast_one]
  exact cancel_step _ (h.trans_eq e)

end
end EPI.Incidence.Coble.SmoothingWithArcs
