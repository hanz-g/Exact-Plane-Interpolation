import EPIPaperICommonApplicationBothPeriods
import EPIEllipticMarkedCubicChangeLabels
import EPIPaperIScalarPrimitiveModel

/-! The two tests use only the order of the period. The residue labels are preserved under normalization of any order-two period over a closed residue field. -/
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

open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic.Scalar TopologicalSpace
variable {a : ℤ} {n : ℕ} {w : ℝ}



open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {F : Type u} [Field F] [CharZero F] {S : Type u} [Field S] [Algebra (LaurentSeries F) S]
attribute [local instance] discreteK discreteK'

attribute [local instance] laurentRank
open scoped Valued
open EPI.Elliptic.MarkedCubic
variable [IsAlgClosed F] [Algebra.IsAlgebraic (LaurentSeries F) S] [IsAlgClosed S]
local notation "LF" => LaurentSeries F

/-- Retain the original marking when the base parameter is normalized. -/
def MarkedRows.ByLabel (D : Div) (σ : Fin 9 → Fin 9) : Prop :=
  ∃ c : A.ThreeLines D, c.Simple ∧
    ∃ (F : Type u) (_ : Field F) (_ : CharZero F) (S : Type u) (_ : Field S)
      (_ : Algebra (LaurentSeries F) S) (_ : Algebra.IsAlgebraic (LaurentSeries F) S)
      (_ : IsAlgClosed S) (u : Torus F D), u.label = σ ∧ A.WithParameter c S u

theorem MarkedRows.ByLabel.forget {A : MarkedRows v f s} {σ : Fin 9 → Fin 9}
    (d : A.ByLabel D σ) : A.SingleModel D := by
  obtain ⟨c,h,F,f₀,f₁,S,s₀,s₁,s₂,s₃,u,_,e⟩ := d
  exact ⟨c,h,F,f₀,f₁,S,s₀,s₁,s₂,s₃,u,e⟩

theorem MarkedRows.order_two_period {c : A.ThreeLines D} (d : c.Simple)
    {q : (LaurentSeries F)ˣ} (h : ‖(q:LF)‖ = ‖(EPI.Elliptic.parameter F).val‖^2)
    {u : Torus F D} (t : c.Carries S (EPI.Mixed.numbers D).x.toNat q (u.root^2)
      (unitMap (includePS F) u.line)) : A.ByLabel D u.label := by
  obtain ⟨e,w⟩ := quadratic_period q h
  have k : ‖(↑(Units.map (reparam e).toMonoidHom q) : LF)‖ < 1 := by
    rw [w,Units.val_pow_eq_pow_val,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (Valued.toNormedField.norm_lt_one_iff.mpr (v_parameter F))
      (by decide : 2 ≠ 0)
  have hc := ball_continuous (reparam e) q.ne_zero k (fun _ => reparam_ball e)
  obtain ⟨g,hg⟩ := extend_field (V:=S) ((algebraMap LF S).comp (reparam e))
  have a := LineAtlas.Carries.transfer t (reparam e) hc g hg k
  rw [w,move_root,move_line] at a
  exact ⟨c,d,F,inferInstance,inferInstance,S,inferInstance,inferInstance,inferInstance,
    inferInstance,moveLabels e u,rfl,2,by decide,a⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
