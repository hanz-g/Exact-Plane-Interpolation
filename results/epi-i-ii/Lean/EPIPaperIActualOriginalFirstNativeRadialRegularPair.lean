import EPI.SeamRadialChartModel
import BiranIINativeFlatRegularPair
import BiranIIOriginalFirstDistinctCoordinateRegular
import BiranIINativeNonzeroReesOffCenter

/-! The original radial window's two actual displaced coordinate
generators form a regular sequence, including the quotient by the
first generator. The old exact translation is followed by the very
same mask localization, not a new choice of coordinates or window. -/
namespace EPI.Incidence.Coble.FirstNormalNativeWeight
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial reesAlgebra
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open BiranII.NativeFlatRegularPair BiranII.OriginalFirstDistinctCoordinateRegular
open BiranII.NativeNonzeroReesOffCenter
open scoped AlgebraicGeometry nonZeroDivisors
set_option autoImplicit false
universe u

/- Work with an abstract target ring before specializing to the actual
Ore localization: the Algebra-induced scalar action of f is then the
one used by the strict flat regular-pair theorem. This does not change
the underlying target ring or the mapped elements. -/
private theorem mapped_regular_pair_of_flat_ringHom
    {P A : Type u} [CommRing P] [CommRing A] (f : P →+* A) (hf : f.Flat)
    (a b : P) (ha : a ∈ P⁰) (hb : b ∈ P⁰)
    (hq : Ideal.Quotient.mk (Ideal.span ({a} : Set P)) b ∈
      (P ⧸ Ideal.span ({a} : Set P))⁰) :
    f a ∈ A⁰ ∧ f b ∈ A⁰ ∧
      Ideal.Quotient.mk (Ideal.span ({f a} : Set A)) (f b) ∈
        (A ⧸ Ideal.span ({f a} : Set A))⁰ := by
  let _ : Algebra P A := f.toAlgebra
  let _ : Module.Flat P A := RingHom.flat_algebraMap_iff.mp hf
  exact actual_native_flat_mapped_regular_pair (B := A) a b ha hb hq

variable {K : Type u} [Field K] {W : Ten → Fin 2 → K} {j : Ten}
variable (L : ProjectiveMarks.Window W j)

def originalNativeRadialPivots (i : Fin 2) : LocalRing L := localMap L (delta (W j) i)

theorem actual_original_native_window_mask_ne_zero : L.mask ≠ 0 := by
  intro h
  have hz := L.one
  rw [h,map_zero] at hz
  exact zero_ne_one hz

theorem actual_original_native_radial_pivots_span :
    Ideal.span (Set.range (originalNativeRadialPivots L)) = radialIdeal L := by
  rw [radialIdeal,generators,Ideal.map_span,← Set.range_comp]; rfl

theorem actual_original_native_radial_window_regular_pair :
    let A := LocalRing L
    let J := radialIdeal L
    let x := originalNativeRadialPivots L
    (∀ i, x i ∈ J) ∧ Ideal.span (Set.range x) = J ∧
      Ideal.span ({x 0,x 1} : Set A) = J ∧
      x 0 ∈ A⁰ ∧ x 1 ∈ A⁰ ∧
      Ideal.Quotient.mk (Ideal.span ({x 0} : Set A)) (x 1) ∈
        (A ⧸ Ideal.span ({x 0} : Set A))⁰ := by
  intro A J x
  let P := MvPolynomial (Fin 2) K
  let t : P ≃+* P := (RadialChart.shift (W j)).symm
  let g : P →+* A := localMap L
  let f : P →+* A := g.comp t.toRingHom
  have hf (i : Fin 2) : f (MvPolynomial.X i) = x i :=
    congrArg g (RadialChart.center_X (W j) i)
  have ht : t.toRingHom.Flat := RingHom.Flat.of_bijective t.bijective
  have hg : g.Flat := by
    change (algebraMap P A).Flat
    exact RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat A (Submonoid.powers L.mask))
  have hFlat : f.Flat := ht.comp hg
  let a : P := MvPolynomial.X 0
  let b : P := MvPolynomial.X 1
  have ha : a ∈ P⁰ := mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero (R := K) 0)
  have hb : b ∈ P⁰ := mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero (R := K) 1)
  have hq : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({a} : Set P)) b) :=
    distinct_variable_regular_in_quotient (k := K) (by decide : (0 : Fin 2) ≠ 1)
  have hq' : Ideal.Quotient.mk (Ideal.span ({a} : Set P)) b ∈
      (P ⧸ Ideal.span ({a} : Set P))⁰ :=
    isRegular_iff_mem_nonZeroDivisors.mp
      ⟨hq,fun z z' hz => hq (by simpa only [mul_comm] using hz)⟩
  obtain ⟨h0,h1,h01⟩ := mapped_regular_pair_of_flat_ringHom f hFlat a b ha hb hq'
  have hA : f a = x 0 := hf 0
  have hB : f b = x 1 := hf 1
  rw [hA] at h0
  rw [hB] at h1
  rw [hA,hB] at h01
  have hJ : Ideal.span (Set.range x) = J := actual_original_native_radial_pivots_span L
  have hSet : Set.range x = ({x 0,x 1} : Set A) := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · intro hy
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
      rcases hy with hy|hy
      · exact ⟨0,hy.symm⟩
      · exact ⟨1,hy.symm⟩
  exact ⟨fun i => hJ ▸ Ideal.subset_span (Set.mem_range_self i),hJ,
    (congrArg Ideal.span hSet).symm.trans hJ,h0,h1,h01⟩

theorem actual_original_native_radial_window_integral :
    IsDomain (LocalRing L) ∧ IsIntegral (Above L) := by
  let _ : IsDomain (LocalRing L) := Localization.Away.isDomain
    (actual_original_native_window_mask_ne_zero L)
  have h := actual_original_native_radial_window_regular_pair L
  exact ⟨inferInstance,actual_nonzero_native_rees_proj_integral (radialIdeal L)
    (originalNativeRadialPivots L 0) (h.1 0)
    (nonZeroDivisors.ne_zero h.2.2.2.1)⟩

end
end EPI.Incidence.Coble.FirstNormalNativeWeight
