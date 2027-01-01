import BiranIIDefects
import BiranIINativeSelectedTopTraceSignedCost
import BiranIINativeSelectedMarkedDirectionCorner

/- Paper II (3.1). Keep the same subset of each dependent
   family, weights, disjoint-mark coordinates and twist in all four expressions.
   No geometry, density or very-general-point statement is asserted here. -/
open BiranII BiranII.NativeSelectedMarkedDirectionCorner
open BiranII.NativeSelectedTopTraceSignedCost LinearMap Module
set_option autoImplicit false
universe u v w

theorem BiranII.JointGluing.maximum_of_original_signed_defects {k : Type u} [Field k]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {J : ι → Type w}
    (F : ∀ i, Finset (J i)) (n : ∀ i, J i → ℕ) (p : ∀ i, J i → k × k)
    (d : ι → ℕ) (H : Finset ι → ℤ) (u : ℤ) :
    let β (i : ι) : ℕ := finrank k (ker
      (atSites (fun a : F i => n i a.val) (fun a : F i => p i a.val) (d i)))
    let γ (i : ι) : ℕ := finrank k (Targets k (fun a : F i => n i a.val) ⧸ range
      (atSites (fun a : F i => n i a.val) (fun a : F i => p i a.val) (d i+1)))
    let c (i : ι) : ℤ := (codim (range (selectedMovedTrace F n p d i)) : ℤ)
    let a (i : ι) : ℤ := (jetLength (fun r : F i => n i r.val) : ℤ) - tri (d i)
    bestCorner H c Finset.univ ∅ u →
      maximumAt (defects H a (fun i => β i) (fun i => γ i)) (u + ∑ i, (β i : ℤ)) := by
  intro β γ c a h
  apply defect_max (c := c)
  · intro i
    exact actual_topJetTrace_signed_cost
      (fun r : F i => n i r.val) (fun r : F i => p i r.val) (d i)
  · rw [add_sub_cancel_right]
    exact h
