import EPIPaperICommonApplicationSurvivingOnFast

/-! Choose the small space before choosing any fast extension, on the original curve -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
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
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
open EPI.Mixed EPI.Elliptic EPI.Directional ShortContact
open Filter Topology BiranII BinaryFrame Module
open Disk Branch CentralJets
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
  {X : Actual v fast f} {Y : Actual v slow s}
  {i : Function.Injective v} {D : Div} {P : Powers} {z : ℚ} {m : ℝ}
variable (A : MarkedRows v f s)

open EPI.Elliptic.Binary EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image



def MarkedRows.separatesSurvivors (N : A.G.rows) (D : Div) (P : Powers) (z : ℚ) : Prop :=
  let L := A.survivingOnFast N D P z
  ∀ U : Submodule K (OnFast A.C (EPI.Mixed.residual D P)), U ≤ L →
    (finrank K U:ℤ) = min (finrank K L:ℤ) (fastNeed D P z) →
    Module.Finite K U → ∃ R : A.C.rows,
      A.fastPrevious R D P z = 0 ∧ Disjoint U (A.fastTopImage R D P z)

theorem MarkedRows.separate_survivors (N : A.G.rows) (d : 0 ≤ fastNeed D P z)
    (h : A.separatesSurvivors N D P z) : A.smallFastTest N D P z := by
  have := A.surviving_on_fast_finite (D:=D) (P:=P) (z:=z) N
  obtain ⟨U,k,w,t⟩ := small_subspace (A.survivingOnFast N D P z) _ d
  exact ⟨U,k,w,h U k w t⟩

theorem MarkedRows.fast_from_meeting (N : A.G.rows) (h : MeetsFixed A.F D
    (EPI.Mixed.residual D P) z.den z.num.toNat P.a.toNat P.b.toNat (fastNeed D P z)) :
    A.separatesSurvivors N D P z := by
  intro U _ d k
  obtain ⟨R,f,b⟩ := h U k
  refine ⟨R,f,?_⟩
  have : Module.Finite K ↥(U ⊓ A.fastTopImage R D P z : Submodule K _) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective _)
  rw [disjoint_iff]
  apply Submodule.finrank_eq_zero.mp
  change (finrank K ↥(U ⊓ A.fastTopImage R D P z : Submodule K _):ℤ) ≤ _ at b
  omega

end
end EPI.Incidence.Coble.TwoWeights.Applications
