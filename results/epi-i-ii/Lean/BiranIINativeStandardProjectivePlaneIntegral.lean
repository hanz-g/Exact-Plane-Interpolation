import BiranIINonemptyIntegralProj
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-! The exact standard Proj used by the original selected E_i is
integral over its original field. It uses a degree-one coordinate to
witness the homogeneous zero-prime and the existing integral-Proj lemma. -/
namespace BiranII.NativeStandardProjectivePlaneIntegral
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_native_coordinate_projective_space_integral
    {k : Type u} {ν : Type w} [CommRing k] [IsDomain k] (j : ν) :
    IsIntegral (Proj (MvPolynomial.homogeneousSubmodule ν k)) := by
  let G := MvPolynomial.homogeneousSubmodule ν k
  let a : MvPolynomial ν k := MvPolynomial.X j
  have ha : a ∈ G 1 := MvPolynomial.X_mem_homogeneousSubmodule j
  have hn : a ≠ 0 := MvPolynomial.X_ne_zero j
  have hi : a ∈ HomogeneousIdeal.irrelevant G :=
    HomogeneousIdeal.mem_irrelevant_of_mem G Nat.zero_lt_one ha
  let z : ProjectiveSpectrum G := ⟨⊥,
    by rw [HomogeneousIdeal.toIdeal_bot]; exact Ideal.isPrime_bot,
    fun hj => hn (by
      have hm : a ∈ (⊥ : HomogeneousIdeal G).toIdeal := hj hi
      rw [HomogeneousIdeal.toIdeal_bot] at hm
      exact Ideal.mem_bot.mp hm)⟩
  let _ : Nonempty (Proj G) := ⟨z⟩
  exact BiranII.nonempty_integral_proj G

theorem actual_native_standard_projective_plane_integral
    {k : Type u} [CommRing k] [IsDomain k] :
    IsIntegral (Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)) :=
  actual_native_coordinate_projective_space_integral (none : Option (Fin 2))

theorem actual_native_labelled_coordinate_line_integral
    {k : Type u} [CommRing k] [IsDomain k] :
    IsIntegral (Proj (MvPolynomial.homogeneousSubmodule
      {x : Option (Fin 2) // x ≠ none} k)) :=
  actual_native_coordinate_projective_space_integral
    (⟨some (0 : Fin 2), by simp⟩ : {x : Option (Fin 2) // x ≠ none})

end
end BiranII.NativeStandardProjectivePlaneIntegral
