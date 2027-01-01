import BiranIIOriginalFirstCenterAffineRange
import Mathlib.Algebra.Polynomial.Eval.Coeff
import TauCeti.RingTheory.ReesAlgebra.Grading

/-! Exact coefficient transport of the two affine presentations of the
original first-center Rees algebra. No global ideal-sheaf blowup is used. -/
namespace BiranII.OriginalFirstCenterRangeReesTransport
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalSurfaceAffineZeroMark
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {Y : Scheme.{u}}
variable (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))

private def liftPolynomialEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) : Polynomial R ≃+* Polynomial S :=
  { Polynomial.mapRingHom e.toRingHom with
    invFun := Polynomial.map e.symm.toRingHom
    left_inv := by
      intro x
      change Polynomial.map e.symm.toRingHom (Polynomial.map e.toRingHom x) = x
      have h : e.symm.toRingHom.comp e.toRingHom = RingHom.id R :=
        RingHom.ext e.symm_apply_apply
      exact (Polynomial.map_map e.toRingHom e.symm.toRingHom x).trans
        ((congrArg (fun f : R →+* R => Polynomial.map f x) h).trans
          (Polynomial.map_id (p := x)))
    right_inv := by
      intro x
      change Polynomial.map e.toRingHom (Polynomial.map e.symm.toRingHom x) = x
      have h : e.toRingHom.comp e.symm.toRingHom = RingHom.id S :=
        RingHom.ext e.apply_symm_apply
      exact (Polynomial.map_map e.symm.toRingHom e.toRingHom x).trans
        ((congrArg (fun f : S →+* S => Polynomial.map f x) h).trans
          (Polynomial.map_id (p := x))) }

def originalFirstRangePolynomialEquiv :
    Polynomial (Γ(pullback π (originalParameterProjection k), (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)).val)) ≃+* Polynomial (Polynomial A) :=
  liftPolynomialEquiv (originalFirstCenterRangeCoefficients (v := v) (π := π) (hv := hv))

theorem actual_first_range_polynomial_equiv_apply
    (x : Polynomial (Γ(pullback π (originalParameterProjection k), (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)).val))) :
    (originalFirstRangePolynomialEquiv (v := v) (π := π) (hv := hv)) x = Polynomial.map (originalFirstCenterRangeCoefficients (v := v) (π := π) (hv := hv)).toRingHom x :=
  rfl

private def mapRees {R S : Type u} [CommRing R] [CommRing S] {K : Ideal R}
    (f : R →+* S) (J : Ideal S) (hh : ∀ n : ℕ, (K ^ n).map f = J ^ n) :
    reesAlgebra K →+* reesAlgebra J where
  toFun x := ⟨Polynomial.map f x.val, by
    apply (mem_reesAlgebra_iff J _).mpr
    intro n
    rw [Polynomial.coeff_map, ← hh n]
    exact Ideal.mem_map_of_mem f ((mem_reesAlgebra_iff K _).mp x.property n)⟩
  map_one' := Subtype.ext ((Polynomial.mapRingHom f).map_one)
  map_mul' x y := Subtype.ext ((Polynomial.mapRingHom f).map_mul x.val y.val)
  map_zero' := Subtype.ext ((Polynomial.mapRingHom f).map_zero)
  map_add' x y := Subtype.ext ((Polynomial.mapRingHom f).map_add x.val y.val)

private def mapReesGraded {R S : Type u} [CommRing R] [CommRing S] {K : Ideal R}
    (f : R →+* S) (J : Ideal S) (hh : ∀ n : ℕ, (K ^ n).map f = J ^ n) :
    reesAlgebra.grade K →+*ᵍ reesAlgebra.grade J :=
  { mapRees f J hh with
    map_mem := by
      intro n x hx
      obtain ⟨r, hr, he⟩ := reesAlgebra.mem_grade_iff.mp hx
      have hJ : f r ∈ J ^ n := hh n ▸ Ideal.mem_map_of_mem f hr
      apply reesAlgebra.mem_grade_iff.mpr
      refine ⟨f r, hJ, ?_⟩
      change Polynomial.monomial n (f r) = Polynomial.map f x.val
      exact (Polynomial.map_monomial f).symm.trans (congrArg (Polynomial.map f) he) }

variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

private theorem range_forward_powers (n : ℕ) :
    ((I.ideal (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv))) ^ n).map (originalFirstCenterRangeCoefficients (v := v) (π := π) (hv := hv)).toRingHom =
      (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I)) ^ n := by
  rw [Ideal.map_pow, actual_first_center_range_ideal_readback (v := v) (π := π) (hv := hv) (I := I)]

private theorem range_backward_powers (n : ℕ) :
    ((originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I)) ^ n).map (originalFirstCenterRangeCoefficients (v := v) (π := π) (hv := hv)).symm.toRingHom =
      (I.ideal (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv))) ^ n :=
  (congrArg (fun L : Ideal (Polynomial A) => L.map (originalFirstCenterRangeCoefficients (v := v) (π := π) (hv := hv)).symm.toRingHom)
    (range_forward_powers (v := v) (π := π) (hv := hv) (I := I) n)).symm.trans (Ideal.map_of_equiv (originalFirstCenterRangeCoefficients (v := v) (π := π) (hv := hv)))

def actualFirstRangeReesForward :
    reesAlgebra.grade (I.ideal (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv))) →+*ᵍ reesAlgebra.grade (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I)) :=
  mapReesGraded (originalFirstCenterRangeCoefficients (v := v) (π := π) (hv := hv)).toRingHom (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I))
    (range_forward_powers (v := v) (π := π) (hv := hv) (I := I))

def actualFirstRangeReesBackward :
    reesAlgebra.grade (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I)) →+*ᵍ reesAlgebra.grade (I.ideal (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv))) :=
  mapReesGraded (originalFirstCenterRangeCoefficients (v := v) (π := π) (hv := hv)).symm.toRingHom (I.ideal (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)))
    (range_backward_powers (v := v) (π := π) (hv := hv) (I := I))

theorem actual_first_range_rees_left_inverse :
    Function.LeftInverse (actualFirstRangeReesBackward (v := v) (π := π) (hv := hv) (I := I)) (actualFirstRangeReesForward (v := v) (π := π) (hv := hv) (I := I)) := by
  intro x
  apply Subtype.ext
  change (originalFirstRangePolynomialEquiv (v := v) (π := π) (hv := hv)).symm ((originalFirstRangePolynomialEquiv (v := v) (π := π) (hv := hv)) x.val) = x.val
  exact (originalFirstRangePolynomialEquiv (v := v) (π := π) (hv := hv)).symm_apply_apply _

theorem actual_first_range_rees_right_inverse :
    Function.RightInverse (actualFirstRangeReesBackward (v := v) (π := π) (hv := hv) (I := I)) (actualFirstRangeReesForward (v := v) (π := π) (hv := hv) (I := I)) := by
  intro x
  apply Subtype.ext
  change (originalFirstRangePolynomialEquiv (v := v) (π := π) (hv := hv)) ((originalFirstRangePolynomialEquiv (v := v) (π := π) (hv := hv)).symm x.val) = x.val
  exact (originalFirstRangePolynomialEquiv (v := v) (π := π) (hv := hv)).apply_symm_apply _

theorem actual_first_range_rees_subring_map :
    (((reesAlgebra (I.ideal (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)))).toSubring).map
      (originalFirstRangePolynomialEquiv (v := v) (π := π) (hv := hv)).toRingHom) = (reesAlgebra (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I))).toSubring := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ((actualFirstRangeReesForward (v := v) (π := π) (hv := hv) (I := I)) ⟨y, hy⟩).property
  · intro hx
    let y := (actualFirstRangeReesBackward (v := v) (π := π) (hv := hv) (I := I)) ⟨x, hx⟩
    refine ⟨y.val, y.property, ?_⟩
    exact congrArg Subtype.val ((actual_first_range_rees_right_inverse (v := v) (π := π) (hv := hv) (I := I)) ⟨x, hx⟩)

variable {ι : Type w} (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ l, p l ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (i : ι)

theorem actual_first_range_tau_mem
    [Finite ι] (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
    (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
    (hp : Set.range (p i) ⊆ Set.range v) :
    (originalFirstCenterRangeTau (v := v) (π := π) (hv := hv)) ∈ I.ideal (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)) := by
  let e := originalFirstCenterRangeCoefficients (v := v) (π := π) (hv := hv)
  let s := originalFirstCenterRangeTau (v := v) (π := π) (hv := hv)
  have hX : (Polynomial.X : Polynomial A) ∈ originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I) :=
    actual_first_center_chart_tau_mem (v := v) (π := π) (hv := hv) (I := I) (p := p) (hbase := hbase) (i := i)
      (avoid := avoid) (hI := hI) (hp := hp)
  have hs : e s ∈ originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I) := by
    rw [show e s = Polynomial.X from actual_first_center_range_tau_readback (v := v) (π := π) (hv := hv)]
    exact hX
  have hm : s ∈ ((I.ideal (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv))).map e.toRingHom).comap e.toRingHom := by
    change e s ∈ (I.ideal (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv))).map e.toRingHom
    rw [actual_first_center_range_ideal_readback (v := v) (π := π) (hv := hv) (I := I)]
    exact hs
  rwa [Ideal.comap_map_of_bijective e.toRingHom e.bijective] at hm

theorem actual_first_range_rees_tau_readback
    [Finite ι] (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
    (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
    (hp : Set.range (p i) ⊆ Set.range v) :
    (actualFirstRangeReesForward (v := v) (π := π) (hv := hv) (I := I)) (reesAlgebra.monomialDegreeOne
      (actual_first_range_tau_mem (v := v) (π := π) (hv := hv) (I := I) (p := p) (hbase := hbase) (i := i)
      (avoid := avoid) (hI := hI) (hp := hp))) =
    reesAlgebra.monomialDegreeOne (actual_first_center_chart_tau_mem (v := v) (π := π) (hv := hv) (I := I) (p := p) (hbase := hbase) (i := i)
      (avoid := avoid) (hI := hI) (hp := hp)) := by
  let e := originalFirstCenterRangeCoefficients (v := v) (π := π) (hv := hv)
  let s := reesAlgebra.monomialDegreeOne (actual_first_range_tau_mem (v := v) (π := π) (hv := hv) (I := I) (p := p) (hbase := hbase) (i := i)
      (avoid := avoid) (hI := hI) (hp := hp))
  let t := reesAlgebra.monomialDegreeOne (actual_first_center_chart_tau_mem (v := v) (π := π) (hv := hv) (I := I) (p := p) (hbase := hbase) (i := i)
      (avoid := avoid) (hI := hI) (hp := hp))
  apply Subtype.ext
  change Polynomial.map e.toRingHom s.val = t.val
  calc
    _ = Polynomial.map e.toRingHom (Polynomial.monomial 1 (originalFirstCenterRangeTau (v := v) (π := π) (hv := hv))) :=
      congrArg (Polynomial.map e.toRingHom) (reesAlgebra.coe_monomialDegreeOne _)
    _ = Polynomial.monomial 1 (e (originalFirstCenterRangeTau (v := v) (π := π) (hv := hv))) := Polynomial.map_monomial e.toRingHom
    _ = Polynomial.monomial 1 (Polynomial.X : Polynomial A) :=
      congrArg (Polynomial.monomial 1) (actual_first_center_range_tau_readback (v := v) (π := π) (hv := hv))
    _ = t.val := (reesAlgebra.coe_monomialDegreeOne _).symm

end
end BiranII.OriginalFirstCenterRangeReesTransport
