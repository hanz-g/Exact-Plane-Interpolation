import EPIPaperIActualOriginalTenCenterX0PowerTransport
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.RingTheory.ReesAlgebra.Grading
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.AlgebraMap
import BiranIIActualReesProjection

/-! A graded comparison on the actual original X₀ coefficient ring.
Both directions are coefficientwise on the original Rees polynomials.
The induced absolute Proj comparison is over the canonical Spec base
change; it does not assert any comparison with π⁻¹(D₊(X₀)). -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.RelativeReesCoefficients

open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.PowerTransport

noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

private def mapRees {R S : Type u} [CommRing R] [CommRing S] {J : Ideal R}
    (e : R →+* S) (N : Ideal S)
    (h : ∀ q : ℕ, (J ^ q).map e = N ^ q) : reesAlgebra J →+* reesAlgebra N where
  toFun x := ⟨Polynomial.map e x.val, by
    apply (mem_reesAlgebra_iff N _).mpr
    intro q
    rw [Polynomial.coeff_map, ← h q]
    exact Ideal.mem_map_of_mem e ((mem_reesAlgebra_iff J _).mp x.property q)⟩
  map_one' := Subtype.ext ((Polynomial.mapRingHom e).map_one)
  map_mul' x y := Subtype.ext ((Polynomial.mapRingHom e).map_mul x.val y.val)
  map_zero' := Subtype.ext ((Polynomial.mapRingHom e).map_zero)
  map_add' x y := Subtype.ext ((Polynomial.mapRingHom e).map_add x.val y.val)

private def mapReesGraded {R S : Type u} [CommRing R] [CommRing S] {J : Ideal R}
    (e : R →+* S) (N : Ideal S)
    (h : ∀ q : ℕ, (J ^ q).map e = N ^ q) :
    reesAlgebra.grade J →+*ᵍ reesAlgebra.grade N :=
  { mapRees e N h with
    map_mem := by
      intro q x hx
      obtain ⟨r, hr, he⟩ := reesAlgebra.mem_grade_iff.mp hx
      have hN : e r ∈ N ^ q := h q ▸ Ideal.mem_map_of_mem e hr
      apply reesAlgebra.mem_grade_iff.mpr
      refine ⟨e r, hN, ?_⟩
      change Polynomial.monomial q (e r) = Polynomial.map e x.val
      exact (Polynomial.map_monomial e).symm.trans (congrArg (Polynomial.map e) he) }

variable {K : Type u} [Field K]
variable (a b : Fin 10 → K) (I : (originalPlane K).IdealSheafData)
variable (hI : I = ⨅ i, (originalPointX₀ (a i) (b i)).ker)

local notation "J₀" => I.ideal (nativeX₀AffineOpen K)
local notation "M₀" => EPI.MarkedCenter.center (fun i : Fin 10 => (a i, b i))
local notation "ρ₀" => nativeX₀Coefficients K

include hI in
private theorem reverse_powers (q : ℕ) :
    (M₀ ^ q).map (ρ₀).symm.toRingHom = J₀ ^ q := by
  have h := original_center_power_map a b I hI q
  exact (congrArg (fun P : Ideal (Poly₂ K) => P.map (ρ₀).symm.toRingHom) h).symm.trans
    (Ideal.map_of_equiv (ρ₀))

def originalX₀ReesForward : reesAlgebra.grade J₀ →+*ᵍ reesAlgebra.grade M₀ :=
  mapReesGraded (ρ₀).toRingHom M₀ (original_center_power_map a b I hI)

def originalX₀ReesBackward : reesAlgebra.grade M₀ →+*ᵍ reesAlgebra.grade J₀ :=
  mapReesGraded (ρ₀).symm.toRingHom J₀ (reverse_powers a b I hI)

theorem originalX₀ReesForward_coeff (x : reesAlgebra J₀) (q : ℕ) :
    (originalX₀ReesForward a b I hI x).val.coeff q = (ρ₀) (x.val.coeff q) :=
  Polynomial.coeff_map (ρ₀).toRingHom q

theorem originalX₀ReesBackward_coeff (x : reesAlgebra M₀) (q : ℕ) :
    (originalX₀ReesBackward a b I hI x).val.coeff q = (ρ₀).symm (x.val.coeff q) :=
  Polynomial.coeff_map (ρ₀).symm.toRingHom q

theorem originalX₀Rees_leftInverse :
    Function.LeftInverse (originalX₀ReesBackward a b I hI) (originalX₀ReesForward a b I hI) := by
  intro x
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro q
  change (originalX₀ReesBackward a b I hI
    (originalX₀ReesForward a b I hI x)).val.coeff q = x.val.coeff q
  rw [originalX₀ReesBackward_coeff, originalX₀ReesForward_coeff]
  exact (ρ₀).symm_apply_apply _

theorem originalX₀Rees_rightInverse :
    Function.RightInverse (originalX₀ReesBackward a b I hI) (originalX₀ReesForward a b I hI) := by
  intro x
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro q
  change (originalX₀ReesForward a b I hI
    (originalX₀ReesBackward a b I hI x)).val.coeff q = x.val.coeff q
  rw [originalX₀ReesForward_coeff, originalX₀ReesBackward_coeff]
  exact (ρ₀).apply_symm_apply _

def originalX₀ReesProjIso :
    Proj (reesAlgebra.grade M₀) ≅ Proj (reesAlgebra.grade J₀) :=
  Proj.mapIso (originalX₀ReesForward a b I hI) (originalX₀ReesBackward a b I hI)
    (originalX₀Rees_rightInverse a b I hI) (originalX₀Rees_leftInverse a b I hI)

private theorem degreeZero_compare :
    (originalX₀ReesForward a b I hI).gradedZeroRingHom.comp
        (reesAlgebra.gradeZeroEquiv J₀).toRingHom =
      (reesAlgebra.gradeZeroEquiv M₀).toRingHom.comp (ρ₀).toRingHom := by
  apply RingHom.ext
  intro r
  apply Subtype.ext
  apply Subtype.ext
  change Polynomial.map (ρ₀).toRingHom ((reesAlgebra.gradeZeroEquiv J₀ r).val.val) =
    (reesAlgebra.gradeZeroEquiv M₀ ((ρ₀) r)).val.val
  have hL : (reesAlgebra.gradeZeroEquiv J₀ r).val.val = Polynomial.C r :=
    reesAlgebra.coe_gradeZeroEquiv J₀ r
  have hR : (reesAlgebra.gradeZeroEquiv M₀ ((ρ₀) r)).val.val = Polynomial.C ((ρ₀) r) :=
    reesAlgebra.coe_gradeZeroEquiv M₀ ((ρ₀) r)
  exact (congrArg (Polynomial.map (ρ₀).toRingHom) hL).trans
    ((Polynomial.map_C (ρ₀).toRingHom).trans hR.symm)

/-- The two actual affine Rees projection maps, over the exact original
coefficient comparison; this is not a global relative-Proj square. -/
theorem originalX₀ReesProjIso_over_spec :
    (originalX₀ReesProjIso a b I hI).hom ≫ BiranII.reesProjToBaseSpec J₀ =
      BiranII.reesProjToBaseSpec M₀ ≫
        Spec.map (CommRingCat.ofHom (ρ₀).toRingHom) := by
  change (Proj.mapIso _ _ (originalX₀Rees_rightInverse a b I hI)
    (originalX₀Rees_leftInverse a b I hI)).hom ≫
      (Proj.toSpecZero (reesAlgebra.grade J₀) ≫
        Spec.map (CommRingCat.ofHom (reesAlgebra.gradeZeroEquiv J₀).toRingHom)) =
      (Proj.toSpecZero (reesAlgebra.grade M₀) ≫
        Spec.map (CommRingCat.ofHom (reesAlgebra.gradeZeroEquiv M₀).toRingHom)) ≫
          Spec.map (CommRingCat.ofHom (ρ₀).toRingHom)
  rw [← Category.assoc, Proj.mapIso_hom, Proj.map_toSpecZero]
  simp only [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, degreeZero_compare a b I hI]

end
end EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.RelativeReesCoefficients
