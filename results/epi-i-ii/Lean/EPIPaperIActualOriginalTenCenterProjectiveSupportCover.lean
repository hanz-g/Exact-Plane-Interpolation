import EPIPaperIActualX1FiniteRosterOffMark
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.Data.Finset.Lattice.Fold

/-! The actual finite X₀ roster is closed in the original plane. Its exact
projective ideal-sheaf complement gives the second base arm without changing
the marked points or choosing a global blowup. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover

open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark

noncomputable section
universe u
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem dehomogenize_chartScalar (c : K) :
    dehomogenize K (algebraMap K (chartRing K) c) = MvPolynomial.C c := by
  have h := congrArg (fun f : Poly₂ K →+* Poly₂ K => f (MvPolynomial.C c))
    (EPIPaperI.ActualPlaneChartZero.Reverse.dehomogenize_comp_toChart K)
  change dehomogenize K (EPIPaperI.ActualPlaneChartZero.Reverse.toChart K
    (MvPolynomial.C c)) = MvPolynomial.C c at h
  rw [EPIPaperI.ActualPlaneChartZero.Reverse.toChart_C] at h
  exact h

/-- Each already specified original point is an actual K-section of the
original graded plane's structural coefficient arrow. -/
theorem originalPointX₀_over_coefficients (a b : K) :
    originalPointX₀ a b ≫ Proj.toSpecCoeff (grade K) =
      𝟙 (Spec (CommRingCat.of K)) := by
  let r := Proj.toSpecCoeff (grade K)
  let α := Proj.awayι (grade K) (planeX₀ K) (planeX₀_degree K) Nat.zero_lt_one
  let e := CommRingCat.ofHom (algebraMap K (chartRing K))
  let d := CommRingCat.ofHom (dehomogenize K)
  let h := CommRingCat.ofHom (pointEval a b).toRingHom
  have har : α ≫ r = Spec.map e :=
    Proj.awayι_toSpecCoeff (grade K) (planeX₀_degree K) Nat.zero_lt_one
  have hcoeff : e ≫ d ≫ h = 𝟙 (CommRingCat.of K) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    change pointEval a b (dehomogenize K (algebraMap K (chartRing K) c)) = c
    exact (congrArg (fun t : Poly₂ K => pointEval a b t)
      (dehomogenize_chartScalar c)).trans ((pointEval a b).commutes c)
  change (Spec.map h ≫ (Spec.map d ≫ α)) ≫ r = _
  calc
    _ = Spec.map h ≫ Spec.map d ≫ (α ≫ r) := by simp only [Category.assoc]
    _ = Spec.map h ≫ Spec.map d ≫ Spec.map e :=
      congrArg (fun f => Spec.map h ≫ Spec.map d ≫ f) har
    _ = Spec.map (e ≫ d ≫ h) := by simp only [Spec.map_comp, Category.assoc]
    _ = 𝟙 _ := by rw [hcoeff, Spec.map_id]

theorem originalPointX₀_isClosedImmersion (a b : K) :
    IsClosedImmersion (originalPointX₀ a b) := by
  let m := originalPointX₀ a b
  let r := Proj.toSpecCoeff (grade K)
  let _ : IsSeparated r := by
    change IsSeparated (Proj.toSpecCoeff (grade K))
    rw [Proj.toSpecCoeff_def]
    infer_instance
  have hmr : m ≫ r = 𝟙 (Spec (CommRingCat.of K)) :=
    originalPointX₀_over_coefficients a b
  let _ : IsClosedImmersion (m ≫ r) :=
    hmr.symm ▸ (inferInstance : IsClosedImmersion (𝟙 (Spec (CommRingCat.of K))))
  exact IsClosedImmersion.of_comp m r

private theorem pointKernel_support_in_X₀ (a b : K) :
    ((originalPointX₀ a b).ker.support : Set (originalPlane K)) ⊆
      (originalOpen K : Set (originalPlane K)) := by
  let m := originalPointX₀ a b
  let _ : IsClosedImmersion m := originalPointX₀_isClosedImmersion a b
  let _ : QuasiCompact m := by
    constructor
    intro V _ _
    exact (Set.toFinite (m ⁻¹' V : Set (PrimeSpectrum K))).isCompact
  intro z hz
  change z ∈ (m.ker.support : Set (originalPlane K)) at hz
  rw [Scheme.Hom.support_ker m, m.isClosedEmbedding.isClosed_range.closure_eq] at hz
  obtain ⟨w, rfl⟩ := hz
  let t : (originalOpen K).toScheme := (originalX₀ChartIso K).inv ((affineSpecAt a b) w)
  have hm : m w = (originalOpen K).ι t := by
    change (affineSpecAt a b ≫ parameterization K) w = _
    rw [parameterization_eq_inv_comp_ι, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  exact Eq.mpr (congrArg (fun q : originalPlane K => q ∈ originalOpen K) hm) t.property

private theorem support_inf_subset_union {P : Scheme.{u}} (I J : P.IdealSheafData) :
    ((I ⊓ J).support : Set P) ⊆ (I.support : Set P) ∪ (J.support : Set P) := by
  have hmul : I * J ≤ I ⊓ J := Scheme.IdealSheafData.le_def.mpr fun W => by
    change I.ideal W * J.ideal W ≤ I.ideal W ⊓ J.ideal W
    exact Ideal.mul_le_inf
  calc
    ((I ⊓ J).support : Set P) ⊆ ((I * J).support : Set P) :=
      Scheme.IdealSheafData.support_antitone hmul
    _ = (I.support : Set P) ∪ (J.support : Set P) := by
      rw [Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup]

/-- The support of the actual scheme-theoretic ten-point center is contained
in the same original D₊(X₀), not just on the set of given point images. -/
theorem originalTen_centerSupport_subset_X₀ (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    (I.support : Set (originalPlane K)) ⊆ (originalOpen K : Set (originalPlane K)) := by
  classical
  let J : Fin 10 → (originalPlane K).IdealSheafData := fun i => (originalPointX₀ (a i) (b i)).ker
  have hFin : (Finset.univ : Finset (Fin 10)).inf J = iInf J := by
    apply le_antisymm
    · exact le_iInf fun i => Finset.inf_le (f := J) (Finset.mem_univ i)
    · exact Finset.le_inf fun i _ => iInf_le J i
  have hbound : ∀ s : Finset (Fin 10),
      ((s.inf J).support : Set (originalPlane K)) ⊆ (originalOpen K : Set (originalPlane K)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.inf_empty, Scheme.IdealSheafData.support_top, TopologicalSpace.Closeds.coe_bot]
      exact Set.empty_subset _
    | insert i s _hi ih =>
      rw [Finset.inf_insert]
      intro z hz
      rcases support_inf_subset_union (J i) (s.inf J) hz with hzi | hzs
      · exact pointKernel_support_in_X₀ (a i) (b i) hzi
      · exact ih hzs
  change I = iInf J at hI
  rw [hI, ← hFin]
  exact hbound Finset.univ

theorem originalTen_X₀_sup_centerComplement (a b : Fin 10 → K)
    (I : (originalPlane K).IdealSheafData)
    (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker) :
    originalOpen K ⊔ I.support.compl = ⊤ := by
  apply top_unique
  intro z _
  change z ∈ originalOpen K ∨ z ∉ I.support
  by_cases hz : z ∈ I.support
  · exact Or.inl (originalTen_centerSupport_subset_X₀ a b I hI hz)
  · exact Or.inr hz

/-- The complement leg uses the actual restricted projective ideal, which
is the unit ideal, so this leg of the blowup construction is identity. -/
theorem original_center_complement_restriction_is_unit (I : (originalPlane K).IdealSheafData) :
    I.comap (Scheme.Opens.ι (X := originalPlane K) I.support.compl) = ⊤ := by
  let V : (originalPlane K).Opens := I.support.compl
  change I.comap V.ι = ⊤
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  apply bot_unique
  intro z hz
  have hIz : V.ι z ∈ I.support := by
    rw [Scheme.IdealSheafData.support_comap] at hz
    exact hz
  exact False.elim ((show V.ι z ∉ I.support from z.property) hIz)

end
end EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
