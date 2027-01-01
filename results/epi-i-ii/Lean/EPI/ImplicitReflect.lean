import EPI.ImplicitLinearError

/-! An injective residue differential stays injective modulo every ideal, by extending a left inverse. -/
namespace EPI.Incidence.Implicit
noncomputable section
set_option autoImplicit false

variable {ι κ : Type*} {K : Type*} [Field K] {A B : Type*} [CommRing A] [CommRing B]

variable {ρ : A →+* K} {s : K →+* A} {w : A} {I : Ideal A}
variable {x y a b : A} {u v : D K}

variable {F : κ → Expression ι} {z z' : ι → A} {u₀ t : ι → K} {c : κ → A}

open Matrix

theorem extend_matrix [Fintype ι] [DecidableEq ι] (s : K →+* A)
    (u : ι → K) (F : κ → Expression ι) :
    (LinearMap.toMatrix' (differential F u)).map s =
      LinearMap.toMatrix' (linearPart F 0 (s ∘ u)) := by
  ext i j
  rw [Matrix.map_apply,LinearMap.toMatrix'_apply,LinearMap.toMatrix'_apply]
  have k := linearPart_map s F 0 u (Pi.single j 1)
  rw [map_zero,linearPart_zero,Coble.Rigidity.single_map] at k
  exact congrFun k i

theorem reflect [Finite ι] [Finite κ] (s : K →+* A)
    (d : Function.Injective (differential F u₀))
    (h : ∀ i, linearPart F 0 (s ∘ u₀) z i ∈ I) (i : ι) : z i ∈ I := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  obtain ⟨g,l⟩ := (differential F u₀).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr d)
  let M := (LinearMap.toMatrix' g).map s
  let D := linearPart F 0 (s ∘ u₀)
  have m : M * LinearMap.toMatrix' D = 1 := by
    unfold M D
    rw [← extend_matrix,← Matrix.map_mul,← LinearMap.toMatrix'_comp,l,LinearMap.toMatrix'_id]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have b : M *ᵥ (D z) = z := by
    rw [← LinearMap.toMatrix'_mulVec D z,mulVec_mulVec,m,one_mulVec]
  rw [← b]
  exact Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_left _ (M i j) (h j))

end
end EPI.Incidence.Implicit
