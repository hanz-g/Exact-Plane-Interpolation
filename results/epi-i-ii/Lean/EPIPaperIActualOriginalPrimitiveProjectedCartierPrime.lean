import EPIPaperICommonNefSignedH0
import EPIPaperICommonNefSignedSections
import EPI.SeamLocalDiskResult
import EPI.CobleFamilyPencil
import EPI.CobleIndivisible

/-! Prime effective Cartier representatives on the original marked joint
surface. A nonzero effective native Weil divisor has a strictly future
marked vector, since each of its actual prime classes does. The
indivisibility of a primitive projected class then forces its *actual*
Weil divisor to be one prime with multiplicity one. This retains the
actual scheme ideal, not merely its numerical class. -/
namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal Cusp
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs BlowBase
open TwoWeights.Lattice
attribute [local instance] Hartogs.over MvPolynomial.gradedAlgebra
open Scheme.IdealSheafData TopologicalSpace Order
open EPI.PolynomialJet Bridge IntegralFiber
open Copies (SpecOf)
open TauCeti.AlgebraicGeometry (CodimensionOnePoint)
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Image

open TauCeti.AlgebraicGeometry (SchemeWeilDivisor)
variable {k : Type u} [Field k] {w : Ten → k × k} (i : Function.Injective w)

private theorem native_vectorSum_add [Infinite k]
    (D E : SchemeWeilDivisor (general w)) :
    vectorSum i (D+E) = vectorSum i D + vectorSum i E := by
  apply markedPic_injective i
  simp only [map_add, vectorSum_class]

private theorem native_vectorSum_single [Infinite k]
    (x : CodimensionOnePoint (general w)) :
    vectorSum i (Finsupp.single x 1) = primeVector i x := by
  classical
  simp only [vectorSum, Finsupp.support_single _ (one_ne_zero : (1 : ℤ) ≠ 0),
    Finset.sum_singleton, Finsupp.single_eq_same, one_zsmul]

private theorem native_effective_weil_split
    (D : SchemeWeilDivisor (general w)) (p : 0 ≤ D) (hD : D ≠ 0) :
    ∃ x : CodimensionOnePoint (general w), ∃ E : SchemeWeilDivisor (general w),
      0 ≤ E ∧ D = Finsupp.single x 1 + E := by
  obtain ⟨x,hx⟩ := Finsupp.support_nonempty_iff.mpr hD
  have hpos : 0 < D x :=
    lt_of_le_of_ne (p x) (Ne.symm (Finsupp.mem_support_iff.mp hx))
  have hle : (Finsupp.single x (1 : ℤ)) ≤ D := by
    intro y
    by_cases hy : y = x
    · subst y
      rw [Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_eq_of_ne hy]
      exact p y
  refine ⟨x,D-Finsupp.single x 1,sub_nonneg.mpr hle,?_⟩
  abel

private theorem native_effective_weil_vector_ne_zero [Infinite k]
    (p : StrictBound w) (D : SchemeWeilDivisor (general w)) (hD : 0 ≤ D) (hn : D ≠ 0) :
    vectorSum i D ≠ 0 := by
  obtain ⟨x,E,hE,r⟩ := native_effective_weil_split D hD hn
  have hp : 0 < (projection (primeVector i x)).1 :=
    (p (primeVector_effective i x).1 (primeVector_effective i x).2).1
  have hq : 0 ≤ (projection (vectorSum i E)).1 := by
    by_cases h : vectorSum i E = 0
    · rw [h,project_zero]
      exact le_rfl
    · exact (p (effective_vector i E hE) h).1.le
  intro h
  rw [r,native_vectorSum_add i,native_vectorSum_single i] at h
  have hz := congrArg (fun A : Div => (projection A).1) h
  rw [project_add,project_zero] at hz
  change (projection (primeVector i x)).1 + (projection (vectorSum i E)).1 = 0 at hz
  omega

/-- Every actual effective Cartier representative of a primitive projected
class is literally the reduced closure of an actual codimension-one point. -/
theorem actual_primitive_projection_cartier_prime [Infinite k] (p : StrictBound w)
    {A : Div} {B : (general w).IdealSheafData} (c : B.IsEffectiveCartier)
    (h : divisor c = signed i A) (u : Primitive (projection A)) :
    ∃ x : CodimensionOnePoint (general w), B = closureIdeal x := by
  have : AlgebraicGeometry.IsNoetherian (general w) := noetherian_ten w
  have : IsIntegral (general w) := integral (separate i)
  have : ∀ x : general w, UniqueFactorizationMonoid ((general w).presheaf.stalk x) :=
    factorial_ten i
  have := TauCeti.AlgebraicGeometry.IsNormalScheme.of_uniqueFactorizationMonoid_stalk (X:=general w)
  let D : SchemeWeilDivisor (general w) := (ofEffectiveCartier c).toWeilDivisor
  have hD : 0 ≤ D := (isEffective_iff_toWeilDivisor_nonneg _).mp
    (isEffective_ofEffectiveCartier c)
  have hclass : (weilClass i D).toMul = divisor c := by
    change (weilToLineBundleClassHom (general w) (ofEffectiveCartier c).toWeilDivisor).toMul = _
    rw [weilToLineBundleClassHom_toWeilDivisor]
    exact toLineBundleClass_ofEffectiveCartier c
  have hv : vectorSum i D = A :=
    signed_injective i ((vector_eq_signed i D).trans (hclass.trans h))
  have hA : A ≠ 0 := projection_nonzero u
  have hn : D ≠ 0 := by
    intro hzero
    apply hA
    rw [← hv,hzero]
    simp [vectorSum]
  obtain ⟨x,E,hE,r⟩ := native_effective_weil_split D hD hn
  have hsum : A = primeVector i x + vectorSum i E := by
    rw [← hv,r,native_vectorSum_add i,native_vectorSum_single i]
  have heff : Effective w A := by
    rw [← hv]
    exact effective_vector i D hD
  have hI : Coble.Integral w A := p.integral heff u
  have hzero : vectorSum i E = 0 :=
    (hI.2.2 (primeVector_effective i x).1 (effective_vector i E hE) hsum).resolve_left
      (primeVector_effective i x).2
  have hEzero : E = 0 := by
    by_contra hne
    exact native_effective_weil_vector_ne_zero i p E hE hne hzero
  have hsingle : D = Finsupp.single x 1 := by
    rw [r,hEzero,add_zero]
  have hw : (ofEffectiveCartier c).toWeilDivisor =
      (ofEffectiveCartier (codim_cartier i x)).toWeilDivisor := by
    change D = _
    exact hsingle.trans (toWeilDivisor_ofEffectiveCartier_vanishingIdeal_closure_singleton x).symm
  have he : ofEffectiveCartier c = ofEffectiveCartier (codim_cartier i x) :=
    toWeilDivisorHom_injective (by simpa only [toWeilDivisorHom_apply] using hw)
  exact ⟨x,(ofEffectiveCartier_eq_iff c (codim_cartier i x)).mp he⟩

variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {P : Fin 2 → Geometric K}
variable {T : FastContacts.Family e v f}

theorem actual_original_joint_primitive_integral_representatives
    (H : LocalModel e v f s P T) (F : Div) (u : Primitive F) :
    let j := H.rigid.1.marks.inj (sites_injective e)
    ∃ x y : CodimensionOnePoint (general v),
      divisor (codim_cartier j x) = signed j F ∧
      divisor (codim_cartier j y) = signed j (F+Coble.canonical) ∧
      IsIntegral (closureIdeal x).subscheme ∧ IsIntegral (closureIdeal y).subscheme ∧
      betti (Geometric K) (signed j F) 0 = 1 ∧
      betti (Geometric K) (signed j (F+Coble.canonical)) 0 = 1 := by
  intro j
  obtain ⟨B,c,eB⟩ := effective_cartier j (u.toNull.effective v)
  obtain ⟨C,d,eC⟩ := effective_cartier j (u.toNull.adjacent v)
  have hF : Primitive (projection F) := by rw [u.toNull.fixed]; exact u
  have hE : Primitive (projection (F+Coble.canonical)) := by rw [u.toNull.shifted]; exact u
  obtain ⟨x,hx⟩ := actual_primitive_projection_cartier_prime j H.rigid.1.strict_bound c eB hF
  obtain ⟨y,hy⟩ := actual_primitive_projection_cartier_prime j H.rigid.1.strict_bound d eC hE
  subst B
  subst C
  obtain ⟨_,_,h1,h2,_⟩ := u.geometric e H.rigid.1.marks.dim j
  have hd := (u.toNull.adjacent v).1
  rw [h0_eq u.degree.le,Coble.sections,EPI.PolynomialJet.system_dimension] at h1
  rw [h0_eq hd,Coble.sections,EPI.PolynomialJet.system_dimension] at h2
  exact ⟨x,y,eB,eC,inferInstance,inferInstance,
    (signed_sections j F u.degree.le).trans h1,(signed_sections j (F+Coble.canonical) hd).trans h2⟩

end
end EPI.Incidence.Coble.GeometricNef
