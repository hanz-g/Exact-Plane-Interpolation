import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Algebra.Polynomial.FieldDivision

/-! Actual topology of the affine polynomial line over any field:
each proper closed subset of its literal prime spectrum is finite,
and all its points are closed points of that same spectrum. A nonzero
element of the defining ideal gives a finite Artinian quotient after
monic normalization. No assumption of algebraic closure. This is
the affine topology input for the genuine retained seam curve. -/
namespace BiranII.NativeAffineLineProperClosedFinite
open Polynomial
open scoped Polynomial
set_option autoImplicit false
universe u

theorem actual_native_affine_line_proper_closed_finite_closed_points
    (k : Type u) [Field k] (C : Set (PrimeSpectrum k[X]))
    (hC : IsClosed C) (hProper : C ≠ Set.univ) :
    C.Finite ∧ ∀ x ∈ C, IsClosed ({x} : Set (PrimeSpectrum k[X])) := by
  obtain ⟨J,rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal C).mp hC
  have hJ : J ≠ ⊥ := by
    intro he
    apply hProper
    rw [he,PrimeSpectrum.zeroLocus_bot]
  obtain ⟨f,hf,hfn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  let g : k[X] := f * Polynomial.C f.leadingCoeff⁻¹
  have hg : g.Monic := Polynomial.monic_mul_leadingCoeff_inv hfn
  let I : Ideal k[X] := Ideal.span ({g} : Set k[X])
  have hgJ : g ∈ J := Ideal.mul_mem_right _ J hf
  have hIJ : I ≤ J := (Ideal.span_singleton_le_iff_mem J).mpr hgJ
  let _ : Module.Finite k (k[X] ⧸ I) := hg.finite_quotient
  let _ : IsArtinianRing (k[X] ⧸ I) := IsArtinianRing.of_finite k _
  have hR : Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) =
      PrimeSpectrum.zeroLocus (I : Set k[X]) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker]
  have hFin : (PrimeSpectrum.zeroLocus (I : Set k[X])).Finite := by
    rw [← hR]
    exact Set.finite_range _
  refine ⟨hFin.subset (PrimeSpectrum.zeroLocus_anti_mono_ideal hIJ),?_⟩
  intro x hx
  have hxf : f ∈ x.asIdeal :=
    (PrimeSpectrum.mem_zeroLocus x (J : Set k[X])).mp hx hf
  have hxne : x.asIdeal ≠ ⊥ := by
    intro he
    rw [he] at hxf
    exact hfn (Ideal.mem_bot.mp hxf)
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr
    (x.isPrime.isMaximal_of_ne_bot hxne)

end BiranII.NativeAffineLineProperClosedFinite
