import EPI.MatchPrefix

/-! Encode projection to any quotient by testing against the annihilator.
The rank of the family of resulting coefficient vectors is the increase
in dimension from adjoining the original vectors. -/
namespace EPI.Matching
open Finset Module LinearMap
noncomputable section
set_option autoImplicit false

variable {I : Type*} [DecidableEq I]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

def vectors (K : Type*) [Field K] [Module K V] (v : Fin n → V) : Submodule K V :=
  Submodule.span K (Set.range v)

def tests (U : Submodule K V) (v : Fin n → V) : U.dualAnnihilator →ₗ[K] (Fin n → K) where
  toFun f i := f.val (v i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tests_kernel (U : Submodule K V) (v : Fin n → V) :
    (ker (tests U v)).map U.dualAnnihilator.subtype = (U ⊔ vectors K v).dualAnnihilator := by
  ext f
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · rintro ⟨g,hg,rfl⟩
    have h : U ⊔ vectors K v ≤ ker g.val := by
      apply sup_le
      · exact fun z hz => mem_ker.mpr ((Submodule.mem_dualAnnihilator _).mp g.property z hz)
      rw [vectors,Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact mem_ker.mpr (congrFun (mem_ker.mp hg) i)
    exact fun w hw => mem_ker.mp (h hw)
  intro e
  have h : f ∈ U.dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).mpr (fun w hw => e w (Submodule.mem_sup_left hw))
  refine ⟨⟨f,h⟩,mem_ker.mpr ?_,rfl⟩
  funext i
  exact e _ (Submodule.mem_sup_right (show v i ∈ vectors K v from Submodule.subset_span (Set.mem_range_self i)))

theorem tests_size [FiniteDimensional K V] (U : Submodule K V) (v : Fin n → V) :
    finrank K U + finrank K (range (tests U v)) = finrank K ↥(U ⊔ vectors K v) := by
  have a := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=↥U.dualAnnihilator) (V₂:=Fin n → K) (tests U v)
  have b := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have c := Subspace.finrank_add_finrank_dualAnnihilator_eq (U ⊔ vectors K v)
  rw [← tests_kernel,Submodule.finrank_map_subtype_eq] at c
  omega

theorem vectors_apply {W : Type*} [AddCommGroup W] [Module K W]
    (b : Basis (Fin n) K W) (f : W →ₗ[K] V) :
    vectors K (fun i => f (b i)) = range f := by
  rw [vectors,show (fun i => f (b i)) = f ∘ b from rfl,Set.range_comp,← Submodule.map_span,
    b.span_eq,Submodule.map_top]

end
end EPI.Matching
