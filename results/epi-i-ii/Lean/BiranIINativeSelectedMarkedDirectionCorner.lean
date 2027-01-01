import BiranIINativeTopJetTraceSelection

/-! Realize one simultaneous corner using actual moved affine marks on
every selected branch. The full marked roster, not merely the positive
weight subset, undergoes the same invertible motion on its branch.
The original central family is indexed by ι itself (Finset.univ), not a subtype with a different corner function. The actual selected-family theorem can use this very same sigma direction.
No claim about derived H¹ or the actual geometric restriction map is
made here. -/
namespace BiranII.NativeSelectedMarkedDirectionCorner
open BiranII BiranII.NativeTopJetTraceMotion BiranII.NativeTopJetTraceSelection
open Module LinearMap
set_option autoImplicit false
noncomputable section
universe u v w z
variable {k : Type u} [Field k] [CharZero k]
variable {ι : Type v} [DecidableEq ι] {J : ι → Type w}

/-- The literal direction input of the original physical family
theorem, obtained from the same actual full marked pairs. -/
def nativeSigmaDirectionsFromPairs (P : ∀ i, J i → k × k) (a : Σ i, J i) :
    Fin 2 → k := fun j => if j = 0 then (P a.1 a.2).1 else (P a.1 a.2).2

set_option linter.unusedSectionVars false in
theorem actual_native_sigma_direction_pair
    (P : ∀ i, J i → k × k) (i : ι) (a : J i) :
    (nativeSigmaDirectionsFromPairs P ⟨i,a⟩ 0,
      nativeSigmaDirectionsFromPairs P ⟨i,a⟩ 1) = P i a := by
  simp [nativeSigmaDirectionsFromPairs]

theorem actual_native_sigma_direction_pairwise
    (P : ∀ i, J i → k × k) (hP : ∀ i, Function.Injective (P i)) :
    ∀ i, Pairwise (fun a b : J i =>
      nativeSigmaDirectionsFromPairs P ⟨i,a⟩ ≠ nativeSigmaDirectionsFromPairs P ⟨i,b⟩) := by
  intro i a b hab hEq
  apply hab
  apply hP i
  have hh := congrArg (fun f : Fin 2 → k => (f 0,f 1)) hEq
  exact (actual_native_sigma_direction_pair P i a).symm.trans
    (hh.trans (actual_native_sigma_direction_pair P i b))

/-- The actual finite selected families of weights/points, indexed by
the same retained branch labels and their own full marked rosters. -/
def selectedMovedTrace (F : ∀ i, Finset (J i)) (n : ∀ i, J i → ℕ)
    (p : ∀ i, J i → k × k) (d : ι → ℕ) (i : ι) :
    LinearMap.ker (atSites (fun a : F i => n i a.val) (fun a : F i => p i a.val) (d i+1)) →ₗ[k] Layer k (d i) :=
  topJetTrace (fun a : F i => n i a.val) (fun a : F i => p i a.val) (d i)

theorem actual_all_original_marked_direction_corner
    [Fintype ι] (F : ∀ i, Finset (J i)) (n : ∀ i, J i → ℕ)
    (p : ∀ i, J i → k × k) (hp : ∀ i, Function.Injective (p i)) (d : ι → ℕ)
    {V : Type z} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (r : ∀ i : ι, V →ₗ[k] Layer k (d i)) :
    ∃ P : ∀ i, J i → k × k,
      (∀ i, Function.Injective (P i)) ∧
      (∀ i a, p i a ≠ 0 → P i a ≠ 0) ∧
      (∀ i : ι, ∃ a b t : k, ∃ ht : t ≠ 0,
        P i = movedJetMarks (p i) a b t ht) ∧
      (∀ i, codim (range (selectedMovedTrace F n P d i)) =
        codim (range (selectedMovedTrace F n p d i))) ∧
      (∀ i : ι,
        Module.finrank k (ker (atSites (fun a : F i => n i a.val) (fun a : F i => P i a.val) (d i))) =
          Module.finrank k (ker (atSites (fun a : F i => n i a.val) (fun a : F i => p i a.val) (d i))) ∧
        Module.finrank k (Targets k (fun a : F i => n i a.val) ⧸
          range (atSites (fun a : F i => n i a.val) (fun a : F i => P i a.val) (d i+1))) =
          Module.finrank k (Targets k (fun a : F i => n i a.val) ⧸
            range (atSites (fun a : F i => n i a.val) (fun a : F i => p i a.val) (d i+1)))) ∧
      bestCorner (outerCount r)
        (fun i : ι => (codim (range (selectedMovedTrace F n p d i)) : ℤ))
        Finset.univ ∅
        (finrank k (accepted r (fun i : ι => range (selectedMovedTrace F n P d i)) Finset.univ) : ℤ) := by
  classical
  let _ : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
  let NN (i : ι) (a : F i) := n i a.val
  let PP (i : ι) (a : F i) := p i a.val
  let D := actualMovedTopJetTraceImages NN PP d
  let c (i : ι) := codim (range (selectedMovedTrace F n p d i))
  have hSel (i : ι) : selects D c i :=
    actual_top_jet_trace_selectability NN PP d i
  obtain ⟨W,hW,hBest⟩ := independent_restrictions r D c hSel
  have hMotion (i : ι) : ∃ a b t : k, ∃ ht : t ≠ 0,
      W i = range (topJetTrace (NN i) (movedJetMarks (PP i) a b t ht) (d i)) :=
    (hW i).1
  choose a b t ht hMotion using hMotion
  let P (i : ι) : J i → k × k :=
    movedJetMarks (p i) (a i) (b i) (t i) (ht i)
  have hRange (i : ι) : range (selectedMovedTrace F n P d i) = W i :=
    (hMotion i).symm
  refine ⟨P,?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact actual_moved_jet_marks_injective (p i) (hp i) (a i) (b i) (t i) (ht i)
  · intro i j hj
    exact actual_moved_jet_marks_nonzero (p i) j hj (a i) (b i) (t i) (ht i)
  · exact fun i => ⟨a i,b i,t i,ht i,rfl⟩
  · intro i
    rw [hRange i]
    exact (hW i).2
  · intro i
    have hL := actual_moved_jet_kernel_cokernel_finrank (NN i) (PP i) (d i)
      (a i) (b i) (t i) (ht i)
    have hU := actual_moved_jet_kernel_cokernel_finrank (NN i) (PP i) (d i+1)
      (a i) (b i) (t i) (ht i)
    exact ⟨hL.1,hU.2⟩
  · rw [show (fun i : ι => range (selectedMovedTrace F n P d i)) = W from funext hRange]
    exact hBest

end
end BiranII.NativeSelectedMarkedDirectionCorner
