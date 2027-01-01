import EPIPaperICommonSpecializationImage
import EPIPaperICommonApplicationGraphTransfer

/-! I, A. From both equal-weight germ bounds to the two actual auxiliary systems. -/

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
variable {A : MarkedRows v f s}

open EPI.Elliptic.Binary EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image


attribute [local instance] openAlgebra
variable {T : Div} {q p a c : ℕ}

open scoped Polynomial
open EPI.MovingZero.Binary (liftsKernel initialJets kernel_readout)
variable (U : Submodule K (OnFast A.C (EPI.Mixed.residual D P)))

open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble (restrictTo)
open MvPolynomial hiding X C constantCoeff
open EPI.Incidence.Coble.BlowBase (coordsOf)
open EPI.Incidence.Coble.ProjCoordinates
variable (N : A.G.rows)
variable {O : Fin 2 → K}

variable {Q : Fin 2 → K} (b : A.PointedFast Q)

open TauCeti.AlgebraicGeometry (InvertibleSheaf)

open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct
variable {O₀ : A.C.ideal.subscheme.Opens}
open EPI.NativeSymmetricLineSheaf
open EPIPaperI.ActualInitialWeightIdeals
open EPI.NativeMatchedPoleFirstOrder
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open EPI.NativeProjectedClosedJet EPI.NativeClosedBundleSectionKernel
open EPI.FastChain (ChainTest Family)
variable {k R : Type u} [Field k] [CommRing R] [Algebra R K]
  {ρ : R →+* k} {π : R}
  {W Z : Type u} [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]

section
/-! I, A. Exact identification of the two fast jet kernels with the requested dimensions for the selected powers, including the clipped deficit. -/
open BinaryFrame.Presented
open EPI.Incidence.Coble.AlgebraicGerm.EqualRay
open EPI.FastChain.EqualRay
open EPI.Incidence.Coble.ActualTail
variable {j n : ℕ} {t : EPI.Moment.Rotation.Model j n}
  {D₀ : Subdivision t} {x₀ : Fin 3 → k} {u₀ : ℤ}
  {G₀ : Type*} [AddCommGroup G₀] [Module K G₀]

theorem equal_deficit (t : EPI.Moment.Rotation.Model j n) :
    fastNeed (AlgebraicGerm.EqualRay.system j n) (AlgebraicGerm.EqualRay.powers t) t.z = t.δ := by
  exact actual_uniform_fast_need j n t.a t.b t.z

theorem equal_dimensions [CharZero k] (t : EPI.Moment.Rotation.Model j n)
    (ha : ∀ i, x₀ i ≠ 0) :
    finrank k (Space t x₀ (pair (AlgebraicGerm.EqualRay.system j n) fast)) = 0 ∧
    finrank k (Space t x₀ (pair (AlgebraicGerm.EqualRay.system j n) fast + 1)) +
      (fastNeed (AlgebraicGerm.EqualRay.system j n) (AlgebraicGerm.EqualRay.powers t) t.z).toNat = t.a := by
  have p : pair (AlgebraicGerm.EqualRay.system j n) fast = EPI.Tail.e j n := actual_tail_equal_fast_pair j n
  obtain ⟨e,_,r⟩ := t.rank ha
  rw [p]
  constructor
  · rw [Space,LinearMap.ker_eq_bot.mpr e,finrank_bot]
  have w : 0 ≤ fastNeed (AlgebraicGerm.EqualRay.system j n) (AlgebraicGerm.EqualRay.powers t) t.z :=
    (actual_parameters_fast_bounds t.parameters).1
  rw [equal_deficit] at w ⊢
  unfold Space
  omega
end

section
/-! I, A. Recognize the requested marked extension row directly from one tuple of coefficient checks on its actual weighted sections. -/
open BinaryFrame.Presented
open EPI.Incidence.Coble.AlgebraicGerm.EqualRay
open EPI.FastChain.EqualRay
open EPI.Incidence.Coble.ActualTail
variable {j n : ℕ} {t : EPI.Moment.Rotation.Model j n}
  {D₀ : Subdivision t} {x₀ : Fin 3 → k} {u₀ : ℤ}
  {G₀ : Type*} [AddCommGroup G₀] [Module K G₀]
open EPI.FastChain (posLine negLine prescribedRow onCut companion prescribed_det)
variable {J : Scheme.{u}} [J.Over (Spec (.of K))]
  {L M B : InvertibleSheaf J} {I H : J.IdealSheafData}

def germRow (K : Type u) [Field K] {J : Scheme.{u}} [J.Over (Spec (.of K))]
    (M : InvertibleSheaf J) (H : J.IdealSheafData) (L : InvertibleSheaf J)
    (D₀ : Subdivision t) (x₀ : Fin 3 → k) (E : ℤ) :=
  ∃ (B N : InvertibleSheaf J) (r : EPI.ExtRow B.obj N.obj),
    Nonempty (B.obj ⊗ N.obj ≅ M.obj) ∧
    let _ := line_row_qc B N r
    AtOneGerm.{u} K (actualSaturatedWeightedSections (K:=K) r.i r.p H
      (EPI.FastChain.EqualRay.weight t) (t.a-1) L.obj) D₀ x₀ E

theorem germRow.bound (h : germRow K M H L D₀ x₀ u₀)
    (hb : Function.Injective x₀) (ha : ∀ i, x₀ i ≠ 0) :
    anyBound K M H (EPI.FastChain.EqualRay.weight t) (t.a-1) L (finrank k (Space t x₀ u₀)) := by
  obtain ⟨B,N,r,e,hr⟩ := h
  let _ := line_row_qc B N r
  exact ⟨B,N,r,e,(AtOneGerm.bound hr hb ha).2⟩
end

section
/-! I, A. The two tests use one tuple of branch points and one subdivision. The chosen determinant rows and sublines may differ. -/
open BinaryFrame.Presented
open EPI.Incidence.Coble.AlgebraicGerm.EqualRay
open EPI.FastChain.EqualRay
open EPI.Incidence.Coble.ActualTail
variable {j n : ℕ} {t : EPI.Moment.Rotation.Model j n}
  {D₀ : Subdivision t} {x₀ : Fin 3 → k} {u₀ : ℤ}
  {G₀ : Type*} [AddCommGroup G₀] [Module K G₀]

theorem MarkedRows.two_germs [CharZero k]
    (hb : Function.Injective x₀) (ha : ∀ i, x₀ i ≠ 0)
    (h : germRow K (conormalBundle A.C.cartier) A.markAtThree
      (A.fastOn (AlgebraicGerm.EqualRay.system j n)) D₀ x₀ (pair (AlgebraicGerm.EqualRay.system j n) fast))
    {q₀ : SpecOf K ⟶ A.C.ideal.subscheme} {q₁ : q₀.ker.IsEffectiveCartier}
    (hq : q₀ ≫ (A.C.ideal.subscheme ↘ Spec (.of K)) = 𝟙 _)
    (l : germRow K (conormalBundle A.C.cartier) A.markAtThree
      (withPole q₁ ⊗ A.fastOn (AlgebraicGerm.EqualRay.system j n))
      D₀ x₀ (pair (AlgebraicGerm.EqualRay.system j n) fast + 1)) :
    A.firstAux (AlgebraicGerm.EqualRay.system j n) (AlgebraicGerm.EqualRay.powers t) t.z ∧
    A.onePole (AlgebraicGerm.EqualRay.system j n) (AlgebraicGerm.EqualRay.powers t) t.z
      (fastNeed (AlgebraicGerm.EqualRay.system j n) (AlgebraicGerm.EqualRay.powers t) t.z).toNat := by
  obtain ⟨e,s⟩ := equal_dimensions t ha
  have a := germRow.bound h hb ha
  have b := germRow.bound l hb ha
  rw [e] at a
  constructor
  · unfold MarkedRows.firstAux
    simp only [Int.toNat_natCast]
    exact a
  refine ⟨q₀,q₁,hq,?_⟩
  simp only [AlgebraicGerm.EqualRay.powers,Int.toNat_natCast]
  exact ⟨_,s.le,b⟩
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
