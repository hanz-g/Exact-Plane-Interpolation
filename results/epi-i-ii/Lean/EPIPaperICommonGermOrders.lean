import EPIPaperICommonGermVanishing

/-! The coefficient order on the disk dominates the stipulated ideal-adic order. -/
namespace EPI.Incidence.Coble.TwoWeights.Branch
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K S : Type u} [Field K] [Field S] [Algebra K S]
variable {v : Ten → K × K} {f s : Bin K} {P : Fin 2 → K} {A B D : Div}
variable {ρ : Coord s →ₐ[K] PowerSeries S}

open AlgebraicGeometry.Scheme.Modules
open Lift (atOpen at_comp at_same cut_before)
open IsLocalRing
variable {Z : Scheme.{u}} [Z.Over (Spec (.of K))] {I : Z.IdealSheafData}
  (T : AtTrace (K:=K) I S) {U : Z.Opens} (h : T.g (closedPoint (PowerSeries S)) ∈ U)


attribute [local instance] BinaryFrame.openAlgebra

include h in
theorem AtTrace.orders [QuasiSeparatedSpace Z] (a : IsAffineOpen U)
    {x : Γ(Z,U)} {n : ℕ} (l : x ∈ I.ideal ⟨U,a⟩ ^ n) :
    PowerSeries.X ^ n ∣ T.read h x := by
  have m : Ideal.map (T.read h) (I.ideal ⟨U,a⟩) ≤ Ideal.span {PowerSeries.X} := by
    apply Ideal.map_le_iff_le_comap.mpr
    exact fun _ k => Ideal.mem_span_singleton.mpr (T.trace h a k)
  have b := Ideal.mem_map_of_mem (T.read h) l
  rw [Ideal.map_pow] at b
  have e := (pow_le_pow_left m n) b
  rwa [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at e

end
end EPI.Incidence.Coble.TwoWeights.Branch
