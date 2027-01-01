import BiranIIBubbleCokernel
import BiranIIDefects

/-! The full inner roster in the genuine native joint interpolation
theorem has one additional singleton-center tag and a finite-subtype
proof. Its lower kernel, upper cokernel, and total fat length are
unchanged; the original singleton signed maximum then needs just one
outer order in the square case. No new jet rank calculation is used. -/
namespace BiranII.JointOrdinary
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u v
variable {k : Type u} [Field k] {ι : Type v} [Fintype ι]

theorem actual_full_inner_selected_roster_zero_defects
    (F : Finset ι) (hF : ∀ i, i ∈ F)
    (n : ι → ℕ) (q : ι → k × k) (r : ℕ)
    (h₀ : planeDim n q r = 0) (h₁ : Subsingleton (bubbleCokernel n q r)) :
    Module.finrank k (LinearMap.ker
      (atSites (fun a : F => n a.val) (fun a : F => q a.val) r)) = 0 ∧
    Module.finrank k (Targets k (fun a : F => n a.val) ⧸ LinearMap.range
      (atSites (fun a : F => n a.val) (fun a : F => q a.val) (r+1))) = 0 ∧
    jetLength (fun a : F => n a.val) = jetLength n := by
  classical
  have hi := (space_empty n q r).mp h₀
  have hs := (bubble_onto_iff n q r).mp h₁
  have hiF : Function.Injective
      (atSites (fun a : F => n a.val) (fun a : F => q a.val) r) := by
    intro x y h
    apply hi
    funext i
    exact congrFun h ⟨i,hF i⟩
  have hsF : Function.Surjective
      (atSites (fun a : F => n a.val) (fun a : F => q a.val) (r+1)) := by
    intro y
    let y' : Targets k n := fun i => y ⟨i,hF i⟩
    obtain ⟨x,hx⟩ := hs y'
    refine ⟨x,?_⟩
    funext a
    exact congrFun hx a.val
  have hb : Subsingleton (bubbleCokernel (fun a : F => n a.val)
      (fun a : F => q a.val) r) := (bubble_onto_iff _ _ _).mpr hsF
  let _ : Subsingleton (bubbleCokernel (fun a : F => n a.val) (fun a : F => q a.val) r) := hb
  let e : F ≃ ι :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i,hF i⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun _ => rfl }
  refine ⟨(space_empty _ _ _).mpr hiF,Module.finrank_zero_of_subsingleton,?_⟩
  unfold jetLength
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem actual_original_single_center_defect_maximum_upper
    {C : Type u} [Fintype C] [Unique C] [DecidableEq C]
    (H : Finset C → ℤ) (a β γ : C → ℤ) (r T : ℕ) (χ b : ℤ)
    (hc : critical T r) (ha : ∀ i, a i = (T : ℤ)-tri r)
    (hβ : ∀ i, β i = 0) (hγ : ∀ i, γ i = 0)
    (hOuter : H ∅ = max (χ - tri r) 0)
    (hMono : H Finset.univ ≤ H ∅)
    (hOuter' : tri r < T → H Finset.univ = max (χ - tri (r+1)) 0)
    (hMax : maximumAt (defects H a β γ) b) :
    b ≤ max (χ - T) 0 := by
  obtain ⟨_,J,hJ⟩ := hMax
  have hCases : J = ∅ ∨ J = Finset.univ := by
    by_cases he : J = ∅
    · exact Or.inl he
    · right
      obtain ⟨i,hi⟩ := Finset.ne_empty_iff_nonempty.mp he
      apply Finset.eq_univ_of_forall
      intro j
      exact (Subsingleton.elim i j) ▸ hi
  have hT := hc.1
  have hU := hc.2
  rcases hCases with h | h
  · subst J
    have hE : defects H a β γ ∅ = H ∅ - ((T : ℤ)-tri r) := by
      simp [defects,corner,ha,hβ,hγ]
    rw [hE,hOuter] at hJ
    omega
  · subst J
    have hE : defects H a β γ Finset.univ = H Finset.univ := by
      simp [defects,corner,hβ,hγ]
    rw [hE] at hJ
    by_cases hPos : tri r < T
    · have h := hOuter' hPos
      omega
    · rw [hOuter] at hMono
      omega

end
end BiranII.JointOrdinary
