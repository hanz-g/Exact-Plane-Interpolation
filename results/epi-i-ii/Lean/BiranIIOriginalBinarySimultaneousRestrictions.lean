import BiranIIFrameFormula

/-! The first assertion of Paper II, Lemma 2.5, without any jet, trace-defect or
prescribed-dimension hypotheses. Apply the existing actual matrix-entry trace formula to the
inclusions W_i. -/
namespace BiranII.OriginalBinarySimultaneousRestrictions
open BiranII Module LinearMap
open scoped BigOperators
set_option autoImplicit false
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {d : ι → ℕ}

def originalBinaryFrameSubspace
    (W : ∀ i, Submodule K (Layer K (d i)))
    (g : ι → (K × K) ≃ₗ[K] (K × K)) (i : ι) :
    Submodule K (Layer K (d i)) :=
  (W i).map (binaryColumns (g i (0,1)) (g i (1,0)) (d i))

theorem actual_original_binary_simultaneous_restrictions
    (r : ∀ i, V →ₗ[K] Layer K (d i))
    (W : ∀ i, Submodule K (Layer K (d i))) :
    generalFrames (fun g =>
      bestCorner (outerCount r) (fun i => (codim (W i) : ℤ)) Finset.univ ∅
        (finrank K (accepted r (originalBinaryFrameSubspace W g) Finset.univ) : ℤ)) := by
  let _ : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  let s : ∀ i, W i →ₗ[K] Layer K (d i) := fun i => (W i).subtype
  let T : ι → ℕ := fun i => tri (d i+1) - finrank K (W i)
  have hN (i : ι) : finrank K (W i) ≤ d i+1 := by
    have h := (W i).finrank_le
    rw [show finrank K (Layer K (d i)) = d i+1 by simp [Layer]] at h
    exact h
  have hw (i : ι) :
      (finrank K (W i) : ℤ) = (tri (d i+1) : ℤ) - T i + (0 : ℕ) := by
    have h := hN i
    have hT : finrank K (W i) ≤ tri (d i+1) := by
      rw [tri_step]
      omega
    dsimp only [T]
    omega
  have hRange (i : ι) : range (s i) = W i := by
    ext x
    change (∃ y : W i, (y : Layer K (d i)) = x) ↔ x ∈ W i
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · intro h
      exact ⟨⟨x,h⟩,rfl⟩
  have hBeta (i : ι) : finrank K (ker (s i)) = 0 := by
    change finrank K (ker (W i).subtype) = 0
    rw [LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective (W i))]
    simp
  have hc (i : ι) :
      (T i : ℤ) - tri (d i) = (codim (W i) : ℤ) := by
    have h := bubble_codim s d T (fun _ => 0) (fun i => by simp [Layer]) hw i
    rw [hRange i,hBeta i] at h
    simpa using h.symm
  have hAct (g : ι → (K × K) ≃ₗ[K] (K × K)) (i : ι) :
      range (columnTrace s (frameEntries g) i) =
        originalBinaryFrameSubspace W g i := by
    change range ((binaryColumns (g i (0,1)) (g i (1,0)) (d i)).comp (s i)) =
      (W i).map (binaryColumns (g i (0,1)) (g i (1,0)) (d i))
    rw [LinearMap.range_comp,hRange i]
  have hDim (g : ι → (K × K) ≃ₗ[K] (K × K)) :
      finrank K (multiSeam r (columnTrace s (frameEntries g))) =
        finrank K (accepted r (originalBinaryFrameSubspace W g) Finset.univ) := by
    have hKer (i : ι) : finrank K (ker (columnTrace s (frameEntries g) i)) = 0 := by
      rw [frame_ker,hBeta]
    have e : (fun i => range (columnTrace s (frameEntries g) i)) =
        originalBinaryFrameSubspace W g := funext (hAct g)
    rw [multi_dim,e]
    simp [hKer]
  have hDef :
      defects (outerCount r) (fun i => (T i : ℤ) - tri (d i))
        (fun i => (finrank K (ker (s i)) : ℤ)) (fun _ => (0 : ℤ)) =
      corner (outerCount r) (fun i => (codim (W i) : ℤ)) := by
    rw [show (fun i => (T i : ℤ) - tri (d i)) =
      (fun i => (codim (W i) : ℤ)) from funext hc]
    funext J
    simp [defects,hBeta]
  obtain ⟨δ,hδ,hOpen⟩ := general_frame_formula r s T (fun _ => 0) hw
  refine ⟨δ,hδ,?_⟩
  intro g hg
  have h : maximumAt
      (defects (outerCount r) (fun i => (T i : ℤ) - tri (d i))
        (fun i => (finrank K (ker (s i)) : ℤ)) (fun _ => (0 : ℤ)))
      (finrank K (multiSeam r (columnTrace s (frameEntries g))) : ℤ) :=
    hOpen g hg
  rw [hDef,hDim g] at h
  exact best_iff.mpr h

end
end BiranII.OriginalBinarySimultaneousRestrictions
