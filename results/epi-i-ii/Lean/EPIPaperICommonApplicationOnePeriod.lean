import EPIPaperIScalarReembed

/-! The geometric comparison uses a single period T^d with d dividing four. A ramified substitution gives every required normalized period. -/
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
variable {F : Type*} [Field F] [CharZero F] {S : Type*} [Field S] [Algebra (LaurentSeries F) S]
attribute [local instance] discreteK discreteK'

attribute [local instance] laurentRank
open scoped Valued


def MarkedRows.WithParameter (c : A.ThreeLines D) (S : Type*) [Field S]
    [Algebra (LaurentSeries F) S] (u : Torus F D) : Prop :=
  ∃ d : ℕ, d ∣ 4 ∧ c.Carries S (EPI.Mixed.numbers D).x.toNat (EPI.Elliptic.parameter F ^ d)
    (u.root^2) (unitMap (includePS F) u.line)

variable [Algebra.IsAlgebraic (LaurentSeries F) S] [IsAlgClosed S]

theorem MarkedRows.with_label_step (c : A.ThreeLines D) {u : Torus F D}
    (j : A.WithParameter c S u) {t : ℕ} (v : 0 < t) :
    ∃ u' : Torus F D, u'.label = u.label ∧ c.Carries S (EPI.Mixed.numbers D).x.toNat (nome F t)
      (u'.root^2) (unitMap (includePS F) u'.line) := by
  obtain ⟨d,⟨l,k⟩,j⟩ := j
  have a : l ≠ 0 := by intro z;rw [z,mul_zero] at k;contradiction
  have r : l*t ≠ 0 := mul_ne_zero a v.ne'
  have eq : Units.map (ramify (K:=F) r).toMonoidHom (EPI.Elliptic.parameter F ^ d) = nome F t := by
    have w : Units.map (ramify (K:=F) r).toMonoidHom (EPI.Elliptic.parameter F) =
        EPI.Elliptic.parameter F ^ (l*t) :=
      Units.ext (by rw [Units.val_pow_eq_pow_val];exact ramify_parameter r F)
    have e : l*t*d = 4*t := by rw [k];ac_rfl
    rw [map_pow,w,← pow_mul,e,nome,← zpow_natCast,Nat.cast_mul,Nat.cast_ofNat]
  obtain ⟨g,h⟩ := extend_ramify (K:=F) r S
  have e : ‖((Units.map (ramify (K:=F) r).toMonoidHom (EPI.Elliptic.parameter F ^ d) : (LaurentSeries F)ˣ)
      : LaurentSeries F)‖ < 1 := by
    rw [eq]
    exact small_nome F v
  have k := LineAtlas.Carries.transfer j (ramify r) (ramify_continuous r F) g h e
  rw [eq,ramify_root,ramify_line] at k
  exact ⟨pullLabels r u,rfl,k⟩

theorem MarkedRows.with_step (c : A.ThreeLines D) {u : Torus F D}
    (j : A.WithParameter c S u) {t : ℕ} (v : 0 < t) :
    ∃ u' : Torus F D, c.Carries S (EPI.Mixed.numbers D).x.toNat (nome F t)
      (u'.root^2) (unitMap (includePS F) u'.line) := by
  obtain ⟨u',_,p⟩ := A.with_label_step c j v
  exact ⟨u',p⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
