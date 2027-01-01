import EPIPaperIIntegralSpecialization
import EPIPaperITwoContactOrders

/-! I, Lemma 3.1. The dimension of reductions of *extending* sections
is exactly the dimension on the fraction field of any arc of marks. This
is bounded below by the very general plane value, even for a non-dense arc. -/
namespace EPI.Incidence.Coble.IntegralSpecialization
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
variable {K ι : Type*} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice
variable {a : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}

theorem jet_kernel_rank (a : Div) (v : Ten → K × K) :
    finrank K (LinearMap.ker (jetRows a v)) = planeDim (ordersOf a) v (a.1.toNat+1) := by
  let n := a.1.toNat+1
  have h := rank_add_planeDim (ordersOf a) v n
  have g := (jetRows a v).finrank_range_add_finrank_ker
  have e : (jetRows a v) = (Normal.matrix v a).mulVecLin := by
    rw [← jet_field]
    apply LinearMap.ext
    intro c
    exact (LinearMap.toMatrix'_mulVec (jetRows a v) c).symm
  have t := (packSource K n).finrank_eq
  rw [lower_dimension] at t
  rw [e,Matrix.finrank_range_mulVecLin] at g
  change (Normal.matrix v a).rank + _ = _ at h
  rw [e]
  exact Nat.add_left_cancel (g.trans (t.symm.trans h.symm))

def extendingRows (a : Div) (b : Ten → PowerSeries K × PowerSeries K) :
    Submodule K (CoeffCol a → K) :=
  reduction (LinearMap.ker (jetRows a (reduceMarks (inc K) b)))

theorem extendingRows_iff {c : CoeffCol a → K} :
    c ∈ extendingRows a b ↔
      ∃ z : CoeffCol a → PowerSeries K, jetRows a b z = 0 ∧ constantCoeff ∘ z = c := by
  have e (z : CoeffCol a → PowerSeries K) :
      inc K ∘ z ∈ LinearMap.ker (jetRows a (reduceMarks (inc K) b)) ↔ jetRows a b z = 0 := by
    rw [LinearMap.mem_ker,← jetRows_map]
    constructor
    · intro h
      exact funext fun i => (laurent_inj K) ((congrFun h i).trans (map_zero _).symm)
    intro h
    rw [h]
    ext
    simp
  exact exists_congr fun z => and_congr_left' (e z)

def polynomialForm (a : Div) (K : Type*) [Field K] : (CoeffCol a → K) →ₗ[K] R K where
  toFun c := Seam.unpack c
  map_add' x y := by simp [Seam.unpack,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Seam.unpack,Pi.smul_apply,Finset.smul_sum,MvPolynomial.smul_monomial,
      RingHom.id_apply]

def extending (a : Div) (b : Ten → PowerSeries K × PowerSeries K) :
    Submodule K (R K) :=
  (extendingRows a b).map (polynomialForm a K)

theorem extending_iff (g : R K) :
    g ∈ extending a b ↔ ∃ z : CoeffCol a → PowerSeries K,
      Smoothing.tests a b (unpack z) = 0 ∧ MvPolynomial.map constantCoeff (unpack z) = g := by
  constructor
  · rintro ⟨c,h,rfl⟩
    obtain ⟨z,m,rfl⟩ := extendingRows_iff.mp h
    exact ⟨z,m,unpack_map _ _⟩
  rintro ⟨z,m,rfl⟩
  exact ⟨_,extendingRows_iff.mpr ⟨z,m,rfl⟩,(unpack_map _ _).symm⟩

theorem extending_special (a : Div) (b : Ten → PowerSeries K × PowerSeries K) :
    extending a b ≤ sections (reduceMarks constantCoeff b) a := by
  rintro _ ⟨c,h,rfl⟩
  obtain ⟨z,r,rfl⟩ := extendingRows_iff.mp h
  apply mem_sections.mpr
  refine ⟨?_,tests_iff.mp ?_⟩
  · change (unpack (constantCoeff ∘ z)).totalDegree ≤ a.1.toNat
    rcases unpack_bound (constantCoeff ∘ z) with e|e
    · simp [e]
    exact Nat.le_of_lt_succ e
  · change jetRows a (reduceMarks constantCoeff b) (constantCoeff ∘ z) = 0
    rw [← jetRows_map,r]
    ext
    simp

instance (a : Div) (b : Ten → PowerSeries K × PowerSeries K) :
    FiniteDimensional K (extending a b) := by
  unfold extending
  infer_instance

theorem extending_dimension (a : Div) (b : Ten → PowerSeries K × PowerSeries K) :
    finrank K (extending a b) =
      planeDim (ordersOf a) (reduceMarks (inc K) b) (a.1.toNat+1) := by
  have inj : Function.Injective (polynomialForm a K) := by
    intro x y h
    exact (pack_unpack x).symm.trans ((congrArg (pack _) h).trans (pack_unpack y))
  exact (Submodule.equivMapOfInjective _ inj (extendingRows a b)).finrank_eq.symm.trans
    ((reduction_rank _).trans (jet_kernel_rank _ _))

theorem extending_lower (a : Div) (b : Ten → PowerSeries K × PowerSeries K) :
    genericDim (ordersOf a) (a.1.toNat+1) ≤ finrank K (extending a b) :=
  (genericDim_le _ _ _).trans_eq (extending_dimension a b).symm

end
end EPI.Incidence.Coble.IntegralSpecialization
