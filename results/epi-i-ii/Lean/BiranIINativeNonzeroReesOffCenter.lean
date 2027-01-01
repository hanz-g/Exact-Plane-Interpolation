import BiranIINonemptyIntegralProj
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.RingTheory.ReesAlgebra.Grading

/-! Actual affine Rees arm. Its homogeneous zero-prime is over the
coefficient basic open of a nonzero element of the marked ideal. -/
namespace BiranII.NativeNonzeroReesOffCenter
open AlgebraicGeometry CategoryTheory reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_nonzero_rees_proj_has_point_over_coefficient_basicOpen
    {R : Type u} [CommRing R] [IsDomain R] (J : Ideal R)
    (a : R) (ha : a ∈ J) (ha0 : a ≠ 0) :
    ∃ z : Proj (grade J), Proj.toSpecCoeff (grade J) z ∈ PrimeSpectrum.basicOpen a := by
  let G := grade J
  let g : reesAlgebra J := monomialDegreeOne ha
  have hg : g ≠ 0 := by
    intro hg0
    have h := congrArg (fun z : reesAlgebra J => z.val) hg0
    change Polynomial.monomial 1 a = 0 at h
    exact ha0 ((Polynomial.monomial_eq_zero_iff a 1).mp h)
  have hg1 : g ∈ G 1 := monomialDegreeOne_mem_grade ha
  have hgi : g ∈ HomogeneousIdeal.irrelevant G :=
    HomogeneousIdeal.mem_irrelevant_of_mem G Nat.zero_lt_one hg1
  let η : ProjectiveSpectrum G := ⟨⊥,
    by rw [HomogeneousIdeal.toIdeal_bot]; exact Ideal.isPrime_bot,
    fun h => hg (by
      have hm : g ∈ (⊥ : HomogeneousIdeal G).toIdeal := h hgi
      rw [HomogeneousIdeal.toIdeal_bot] at hm
      exact Ideal.mem_bot.mp hm)⟩
  have hPre : (Proj.toSpecCoeff G) ⁻¹ᵁ PrimeSpectrum.basicOpen a =
      Proj.basicOpen G (algebraMap R (reesAlgebra J) a) := by
    let u : CommRingCat.of R ⟶ CommRingCat.of ↥(G 0) :=
      CommRingCat.ofHom (algebraMap R (G 0))
    let z : Proj G ⟶ Spec (CommRingCat.of ↥(G 0)) := Proj.toSpecZero G
    calc
      _ = z ⁻¹ᵁ (Spec.map u ⁻¹ᵁ PrimeSpectrum.basicOpen a) := rfl
      _ = z ⁻¹ᵁ PrimeSpectrum.basicOpen (algebraMap R (G 0) a) :=
        congrArg (fun W : (Spec (CommRingCat.of ↥(G 0))).Opens => z ⁻¹ᵁ W)
          (SpecMap_preimage_basicOpen u a)
      _ = Proj.basicOpen G ((algebraMap R (G 0) a : G 0) : reesAlgebra J) :=
        Proj.toSpecZero_preimage_basicOpen G (algebraMap R (G 0) a)
      _ = _ := congrArg (Proj.basicOpen G) (SetLike.GradeZero.coe_algebraMap G a)
  refine ⟨η,?_⟩
  change η ∈ (Proj.toSpecCoeff G) ⁻¹ᵁ PrimeSpectrum.basicOpen a
  rw [hPre]
  change algebraMap R (reesAlgebra J) a ∉ η.asHomogeneousIdeal
  intro hm
  have hz : algebraMap R (reesAlgebra J) a ∈ (⊥ : HomogeneousIdeal G).toIdeal := hm
  rw [HomogeneousIdeal.toIdeal_bot] at hz
  have h := congrArg (fun z : reesAlgebra J => z.val) (Ideal.mem_bot.mp hz)
  change Polynomial.C a = 0 at h
  exact ha0 (Polynomial.C_eq_zero.mp h)

theorem actual_nonzero_native_rees_proj_integral
    {R : Type u} [CommRing R] [IsDomain R] (J : Ideal R)
    (a : R) (ha : a ∈ J) (ha0 : a ≠ 0) : IsIntegral (Proj (grade J)) := by
  obtain ⟨z,_⟩ := actual_nonzero_rees_proj_has_point_over_coefficient_basicOpen J a ha ha0
  let _ : Nonempty (Proj (grade J)) := ⟨z⟩
  exact BiranII.nonempty_integral_proj (grade J)

end
end BiranII.NativeNonzeroReesOffCenter
