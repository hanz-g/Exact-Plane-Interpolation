import BiranIIReesNonzeroChartCover
import BiranIIReesProjActualRead
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! Genuine Proj cover after one degree-zero separator cut. A regular
or domain assumption on the coefficient ring is not needed. -/
noncomputable section
namespace EPI.CobleNativeSeparatorPrimeCover

open AlgebraicGeometry TopologicalSpace BiranII
open scoped AlgebraicGeometry

universe u v
variable {R : Type u} [CommRing R] (J P : Ideal R)
variable {ι : Type v} (g : ι → R) (s : R)
variable (t : ι → actualReesIndex J)

private theorem scaled_monomial_mem
    (Q : Ideal (reesAlgebra J))
    (hSpan : Ideal.span (Set.range g) = P)
    (hScale : ∀ r ∈ P, s*r ∈ J)
    (ht : ∀ i, (t i).val = s*g i)
    (hQ : ∀ i, actualReesMonomial J (t i) ∈ Q)
    (r : R) (hr : r ∈ Ideal.span (Set.range g)) :
    ∀ h : s*r ∈ J, reesAlgebra.monomialDegreeOne h ∈ Q := by
  have hm (a : R) (ha : a ∈ Ideal.span (Set.range g)) : s*a ∈ J :=
    hScale a (hSpan ▸ ha)
  induction hr using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨k,rfl⟩ := ha
    intro h
    have he : reesAlgebra.monomialDegreeOne h = actualReesMonomial J (t k) := by
      apply Subtype.ext
      exact congrArg (Polynomial.monomial 1) (ht k).symm
    exact (congrArg (fun w : reesAlgebra J => w ∈ Q) he).mpr (hQ k)
  | zero =>
    intro h
    convert Ideal.zero_mem Q using 1
    ext1
    simp
  | add a b ha hb hA hB =>
    intro h
    convert Q.add_mem (hA (hm a ha)) (hB (hm b hb)) using 1
    ext1
    simp [mul_add]
  | smul a b hb hB =>
    intro h
    convert Q.mul_mem_left (algebraMap R (reesAlgebra J) a) (hB (hm b hb)) using 1
    ext1
    simp [Polynomial.C_mul_monomial,smul_eq_mul,mul_left_comm]

theorem scaled_charts_cover_on_base_cut
    (hJP : J ≤ P) (hSpan : Ideal.span (Set.range g) = P)
    (hScale : ∀ r ∈ P, s*r ∈ J) (ht : ∀ i, (t i).val = s*g i) :
    Proj.basicOpen (reesAlgebra.grade J) (algebraMap R (reesAlgebra J) s) ≤
      ⨆ i, Proj.basicOpen (reesAlgebra.grade J) (actualReesMonomial J (t i)) := by
  classical
  intro x hx
  let z : ProjectiveSpectrum (reesAlgebra.grade J) := x
  let Q := z.asHomogeneousIdeal.toIdeal
  have hs : algebraMap R (reesAlgebra J) s ∉ Q := hx
  by_contra h
  have hQ (i : ι) : actualReesMonomial J (t i) ∈ Q := by
    by_contra hi
    exact h (Opens.mem_iSup.mpr ⟨i, hi⟩)
  have hxA : x ∈ (⨆ a : actualReesIndex J,
      Proj.basicOpen (reesAlgebra.grade J) (actualReesMonomial J a)) :=
    (nonzero_rees_charts_cover J).ge (Set.mem_univ x)
  obtain ⟨a,ha⟩ := Opens.mem_iSup.mp hxA
  have haQ : actualReesMonomial J a ∉ Q := ha
  have haP : a.val ∈ P := hJP a.property.1
  have haSpan : a.val ∈ Ideal.span (Set.range g) := hSpan.symm ▸ haP
  let hsa : s*a.val ∈ J := hScale a.val haP
  have hM : reesAlgebra.monomialDegreeOne hsa ∈ Q :=
    scaled_monomial_mem J P g s t Q hSpan hScale ht hQ a.val haSpan hsa
  have he : algebraMap R (reesAlgebra J) s * actualReesMonomial J a =
      reesAlgebra.monomialDegreeOne hsa := by
    ext1
    simp [actualReesMonomial,Polynomial.C_mul_monomial]
  exact haQ ((z.isPrime.mul_mem_iff_mem_or_mem.mp ((congrArg (fun w : reesAlgebra J => w ∈ Q) he).mpr hM)).resolve_left hs)

end EPI.CobleNativeSeparatorPrimeCover
