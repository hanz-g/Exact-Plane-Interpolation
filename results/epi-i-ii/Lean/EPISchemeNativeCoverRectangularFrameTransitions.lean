import EPISchemeNativeCoverFrameCocycleMap

/-! A rectangular atlas only needs its actual row and column frame
transitions, once the genuine mixed intersection factors through the
intermediate open. No normalized product geometry is assumed here. -/
noncomputable section
namespace EPI.SchemeNativeCoverFrameCocycle
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {X : Scheme.{u}} {M N : X.Modules}

private theorem restrict_common_top_transition {ι : Type u} {C : ι → X.Opens}
    (F : NativeCoverFrames C M) (G : NativeCoverFrames C N)
    {i j : ι} {U : X.Opens} (hi : U ≤ C i) (hj : U ≤ C j)
    (h : ∃ r : Γ(X,C i ⊓ C j),
      F.on j (C i ⊓ C j) inf_le_right = r • F.on i (C i ⊓ C j) inf_le_left ∧
      G.on j (C i ⊓ C j) inf_le_right = r • G.on i (C i ⊓ C j) inf_le_left) :
    ∃ r : Γ(X,U),
      F.on j U hj = r • F.on i U hi ∧ G.on j U hj = r • G.on i U hi := by
  let k : U ⟶ C i ⊓ C j := homOfLE (le_inf hi hj)
  obtain ⟨r,hF,hG⟩ := h
  let a : Γ(X,U) := X.presheaf.map k.op r
  refine ⟨a,?_,?_⟩
  · have hh := congrArg (M.presheaf.map k.op).hom hF
    rw [F.restrict_on j k hj inf_le_right,Scheme.Modules.map_smul M,
      F.restrict_on i k hi inf_le_left] at hh
    exact hh
  · have hh := congrArg (N.presheaf.map k.op).hom hG
    rw [G.restrict_on j k hj inf_le_right,Scheme.Modules.map_smul N,
      G.restrict_on i k hi inf_le_left] at hh
    exact hh

/-- Given the actual mixed containment, native row and column overlap
scalars, restricted to the same mixed open and multiplied, supply all
top overlap comparisons. The fibres and base are not replaced. -/
theorem sameNativeFrameTransitions_of_rectangular_edges
    {α β : Type u} {C : α × β → X.Opens}
    (F : NativeCoverFrames C M) (G : NativeCoverFrames C N)
    (mix : ∀ a b k l, C (a,k) ⊓ C (b,l) ≤ C (a,l))
    (row : ∀ a k l, let U := C (a,k) ⊓ C (a,l)
      ∃ r : Γ(X,U),
        F.on (a,l) U inf_le_right = r • F.on (a,k) U inf_le_left ∧
        G.on (a,l) U inf_le_right = r • G.on (a,k) U inf_le_left)
    (column : ∀ a b l, let U := C (a,l) ⊓ C (b,l)
      ∃ r : Γ(X,U),
        F.on (b,l) U inf_le_right = r • F.on (a,l) U inf_le_left ∧
        G.on (b,l) U inf_le_right = r • G.on (a,l) U inf_le_left) :
    SameNativeFrameTransitions F G := by
  rintro ⟨a,k⟩ ⟨b,l⟩
  let U := C (a,k) ⊓ C (b,l)
  have h₀ : U ≤ C (a,k) := inf_le_left
  have h₁ : U ≤ C (a,l) := mix a b k l
  have h₂ : U ≤ C (b,l) := inf_le_right
  obtain ⟨r,hrF,hrG⟩ := restrict_common_top_transition F G h₀ h₁ (row a k l)
  obtain ⟨s,hsF,hsG⟩ := restrict_common_top_transition F G h₁ h₂ (column a b l)
  refine ⟨s*r,?_,?_⟩
  · exact hsF.trans ((congrArg (s • ·) hrF).trans (mul_smul s r (F.on (a,k) U h₀)).symm)
  · exact hsG.trans ((congrArg (s • ·) hrG).trans (mul_smul s r (G.on (a,k) U h₀)).symm)

end EPI.SchemeNativeCoverFrameCocycle
