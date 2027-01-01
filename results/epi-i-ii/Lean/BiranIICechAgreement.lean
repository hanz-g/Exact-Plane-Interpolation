import BiranIICechGroups

/-! Equivalence of the degree-zero and degree-two Čech descriptions. -/
namespace BiranII
open Module
noncomputable section
variable {K L ρ : Type*} [Field K] [Field L] [Algebra K L]
  (R : ρ → CoefficientChart K L) (S : ρ → Set (Submodule K L))

def cyclesZero := singlesSpace R ⊓ LinearMap.ker (deltaZero K L ρ)

theorem legs_zero [Nonempty ρ] : Nonempty (legSections R ≃ₗ[K] cyclesZero R) := by
  let F : L →ₗ[K] (ρ → L) := LinearMap.pi (fun _ => LinearMap.id)
  obtain ⟨i⟩ := ‹Nonempty ρ›
  have h : (legSections R).map F = cyclesZero R := by
    ext x
    rw [Submodule.mem_map,cyclesZero,Submodule.mem_inf,LinearMap.mem_ker]
    constructor
    · rintro ⟨z,hz,rfl⟩
      constructor
      · rw [singlesSpace,Submodule.mem_pi]
        exact fun j _ => (mem_legs R z).mp hz j
      funext j k
      exact sub_self z
    rintro ⟨hx,e⟩
    rw [singlesSpace,Submodule.mem_pi] at hx
    have ex (j : ρ) : x i = x j := sub_eq_zero.mp (congrFun (congrFun e j) i)
    refine ⟨x i,(mem_legs R _).mpr ?_,funext ex⟩
    intro j
    rw [ex j]
    exact hx j (Set.mem_univ _)
  rw [← h]
  exact ⟨Submodule.equivMapOfInjective F (fun _ _ e => congrFun e i) _⟩

theorem cech_zero_agrees [Nonempty ρ] : Nonempty (cechZero R ≃ₗ[K] cyclesZero R) := by
  obtain ⟨f⟩ := cech_equiv R
  obtain ⟨g⟩ := legs_zero R
  exact ⟨f.symm.trans g⟩

theorem htwo_iff :
    Subsingleton (cechHTwo R S) ↔
      ∀ x ∈ cyclesTwo R S, ∃ y ∈ facesSpace R S, deltaOne K L ρ y = x := by
  constructor
  · intro h x hx
    have e : (Submodule.Quotient.mk (⟨x,hx⟩ : cyclesTwo R S) : cechHTwo R S) = 0 := h.elim _ _
    exact (Submodule.Quotient.mk_eq_zero _).mp e
  intro h
  refine ⟨?_⟩
  rintro ⟨x⟩ ⟨y⟩
  have hx : (Submodule.Quotient.mk x : cechHTwo R S) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (h x.val x.property)
  have hy : (Submodule.Quotient.mk y : cechHTwo R S) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (h y.val y.property)
  exact hx.trans hy.symm

end
end BiranII
