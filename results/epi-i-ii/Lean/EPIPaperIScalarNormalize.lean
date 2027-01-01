import EPIPaperIScalarSlopeNonzero
import EPIPaperICommonSymmetricChartEquations

/-! Changing a nonzero fibre slope to one multiplies columns and rows by elementary diagonal matrices. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {V W T D : X.Modules} {U O : X.Opens} {m : ℕ}
variable {M L P : InvertibleSheaf X}

open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic.Scalar (pair pair_change pair_smul pair_add map_pair)
variable {j : 𝟙_ X.Modules ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}
variable {C A : Chart j q L.obj}

variable (h : (ShortComplex.mk j q z).ShortExact)
    (g : V ⟶ P.obj)

variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData}

attribute [local instance] openAlgebra
variable (t : Branch.AtTrace (K:=K) I K) (B : Chart j q L.obj)
    (b : t.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ B.domain)
    (p : LineFrame P.obj B.domain)

open EPI.Elliptic.Scalar


theorem scalar_rescale (a : K) (x : scalarSections P M L m) :
    scalarRead t B b p m (fun i => (a^i.val) • x i) =
    shift (PowerSeries.C a) 0 (scalarRead t B b p m x) := by
  funext i
  rw [diagonal]
  change t.taylor b ((B.targetBasis p i).read (baseRingToGlobalSections K X (a^i.val) • x i)) =
    t.taylor b ((B.targetBasis p i).read (x i)) * _
  rw [LineFrame.read_smul]
  refine (_root_.map_smul (t.taylor b) (a^i.val) ((B.targetBasis p i).read (x i))).trans ?_
  rw [Algebra.smul_def,mul_comm,← map_pow]
  rfl

theorem scalar_normalize {u : ℕ → ℕ} {a : K} (ha : a ≠ 0)
    (z : Function.Injective (jets u 1 (scalarRead t B b p m))) :
    Function.Injective (jets u (PowerSeries.C a) (scalarRead t B b p m)) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x k
  have j := (mem_jets _ _ _ x).mp (LinearMap.mem_ker.mpr k)
  have h : (fun i => (a^i.val) • x i : scalarSections P M L m) = 0 := by
    apply z
    rw [map_zero,← LinearMap.mem_ker,mem_jets,scalar_rescale]
    intro i
    rw [shift_comp,mul_one,mul_neg_one,add_zero,
      show shift (PowerSeries.C a) (-(PowerSeries.C a)) (scalarRead t B b p m x) =
        shift (PowerSeries.C a) 0 (shift 1 (-(PowerSeries.C a)) (scalarRead t B b p m x))
        by rw [shift_comp,one_mul,mul_zero,zero_add],diagonal]
    exact dvd_mul_of_dvd_left (j i) _
  funext i
  exact (smul_eq_zero.mp (show (a^i.val) • x i = 0 from congrFun h i)).resolve_left (pow_ne_zero _ ha)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
