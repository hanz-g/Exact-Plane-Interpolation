import BiranIIPairRefine
import BiranIIBubbleDifference

/-! Apply the mixed restriction lemma precisely to Γ(A∩B)
    on the inner blown-up plane. -/
namespace BiranII
open LinearMap
noncomputable section
variable {K ι τ : Type*} [Field K] [CharZero K] (L : Type*) [Field L]
  [Algebra K L] [Algebra (planeRing K) L] [IsScalarTower K (planeRing K) L]
  [IsFractionRing (planeRing K) L] (n : ι → ℕ) (q : ι → K × K) (d : ℕ)
  (R : τ → CoefficientChart K L) (S : τ → Set (Submodule K L))
  (σ : τ → Bool) (W : Bool → τ → Submodule K L)

abbrev innerRefinement :=
  restrictionCover
    (pairMembers (markedAffine L n q) ((atInfinity K d).map (toPlaneField K L)))
    (crossMembers (range (toPlaneField K L))) R S σ W

omit [CharZero K] [IsFractionRing (planeRing K) L] in
theorem refined_bubble [Nonempty τ] (e : innerRefinement L n q d R S σ W)
    (h : Subsingleton (cechHOne R S)) : Subsingleton (bubbleFirst L n q d) := by
  have a := pair_refine _ _ _ _ _ _ _ e h
  have hz (f : affineFunctions K) : (Submodule.Quotient.mk f : bubbleFirst L n q d) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    obtain ⟨x,hx,y,⟨b,hb,rfl⟩,g⟩ := Submodule.mem_sup.mp (a ⟨f,rfl⟩)
    refine Submodule.mem_sup.mpr ⟨f-b,?_,b,?_,sub_add_cancel _ _⟩
    · rw [Submodule.mem_comap,map_sub,← g,add_sub_cancel_right]
      exact hx
    exact ⟨b,hb,rfl⟩
  refine ⟨?_⟩
  rintro ⟨x⟩ ⟨y⟩
  exact (hz x).trans (hz y).symm

end
end BiranII
