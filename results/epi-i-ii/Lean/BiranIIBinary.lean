import BiranIIPosition
import BiranIIDefects

/-! Removing the finite-selection premise by a single relative coordinate
    change on each binary target. -/
namespace BiranII
open Module LinearMap Filter
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

theorem same_motion {ι : Type*} [Finite ι] {d : ι → ℕ}
    (U V : ∀ i, Submodule K (Fin (d i) → K)) :
    ∃ a b t : K, ∃ ht : t ≠ 0, ∀ i,
      transverse (U i) ((V i).map (binaryMotion (d i) a b t ht).toLinearMap) := by
  let _ : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  obtain ⟨a,ha⟩ := (simultaneous_motion U V).exists
  obtain ⟨b,hb⟩ := ha.exists
  obtain ⟨t,hm,ht⟩ := (hb.and (eventually_cofinite_ne 0)).exists
  exact ⟨a,b,t,ht,hm ht⟩

variable {X Y : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [FiniteDimensional K X] [FiniteDimensional K Y]

def movedTrace (s : Y →ₗ[K] (Fin n → K)) (a b t : K) (ht : t ≠ 0) :
    Y →ₗ[K] (Fin n → K) := (binaryMotion n a b t ht).toLinearMap.comp s

omit [FiniteDimensional K Y] [CharZero K] in
theorem trace_range (s : Y →ₗ[K] (Fin n → K)) (a b t : K) (ht : t ≠ 0) :
    range (movedTrace s a b t ht) = (range s).map (binaryMotion n a b t ht).toLinearMap :=
  LinearMap.range_comp _ _

omit [FiniteDimensional K Y] [CharZero K] in
theorem trace_kernel (s : Y →ₗ[K] (Fin n → K)) (a b t : K) (ht : t ≠ 0) :
    ker (movedTrace s a b t ht) = ker s :=
  ker_comp_of_ker_eq_bot _ (ker_eq_bot.mpr (binaryMotion n a b t ht).injective)

/-- Adjacent outer and inner dimensions give the target matching dimension,
    with no transversality hypothesis. -/
theorem adjacent_binary (r : X →ₗ[K] (Fin (n+1) → K)) (s : Y →ₗ[K] (Fin (n+1) → K))
    {T : ℕ} {χ : ℤ} (hc : critical T n) (hi : finrank K (ker s) = 0)
    (hb : (finrank K Y : ℤ) = (tri (n+1) : ℤ) - T)
    (ho : (finrank K X : ℤ) = max (χ - tri n) 0)
    (ho' : tri n < T → (finrank K (ker r) : ℤ) = max (χ - tri (n+1)) 0) :
    ∃ a b t : K, ∃ ht : t ≠ 0,
      (finrank K (seam r (movedTrace s a b t ht)) : ℤ) = max (χ - T) 0 := by
  obtain ⟨a,b,t,ht,h⟩ := same_motion (ι := Unit) (d := fun _ => n+1)
    (fun _ => range r) (fun _ => range s)
  refine ⟨a,b,t,ht,adjacent_seam r _ hc (by simp) ?_ hb ho ho' ?_⟩
  · rw [trace_kernel,hi]
  · intro _
    rw [trace_range]
    exact h ()

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
  {Y' : ι → Type*} [∀ i, AddCommGroup (Y' i)] [∀ i, Module K (Y' i)]
  [∀ i, FiniteDimensional K (Y' i)]

def motionFamily (s : ∀ i, Y' i →ₗ[K] (Fin (d i) → K)) (i : ι) :
    Set (Y' i →ₗ[K] (Fin (d i) → K)) :=
  {q | ∃ a b t : K, ∃ ht : t ≠ 0, q = movedTrace (s i) a b t ht}

omit [∀ i, FiniteDimensional K (Y' i)] [DecidableEq ι] in
theorem selects_binary (s : ∀ i, Y' i →ₗ[K] (Fin (d i) → K)) (i : ι) :
    selects (traceImages (motionFamily s)) (fun i => codim (range (s i))) i := by
  intro T
  obtain ⟨a,b,t,ht,h⟩ := same_motion (d := fun _ : Finset ι => d i) T (fun _ => range (s i))
  refine ⟨_, ⟨movedTrace (s i) a b t ht, ⟨a,b,t,ht,rfl⟩, trace_range _ _ _ _ _⟩, ?_, h⟩
  unfold codim
  rw [LinearEquiv.finrank_map_eq]

/-- The second equality in (3.1) on arbitrary binary traces. The beta terms
    refer to the *original* maps, before moving the tangent coordinates. -/
theorem binary_gluing
    (r : ∀ i, X →ₗ[K] (Fin (d i) → K)) (s : ∀ i, Y' i →ₗ[K] (Fin (d i) → K))
    (k T γ : ι → ℕ) (hd : ∀ i, d i = k i + 1)
    (hw : ∀ i, (finrank K (Y' i) : ℤ) = (tri (k i + 1) : ℤ) - T i + γ i) :
    ∃ q : ∀ i, Y' i →ₗ[K] (Fin (d i) → K),
      (∀ i, q i ∈ motionFamily s i) ∧
      maximumAt (defects (outerCount r) (fun i => (T i : ℤ) - tri (k i))
        (fun i => (finrank K (ker (s i)) : ℤ)) (fun i => (γ i : ℤ)))
        (finrank K (multiSeam r q)) := by
  obtain ⟨q,hq,hm⟩ := simultaneous_defects r (motionFamily s) _ k T γ
    (selects_binary s) (fun i => by simp [hd i]) hw
  have e (i) : ker (q i) = ker (s i) := by
    obtain ⟨a,b,t,ht,he⟩ := (hq i).1
    rw [he,trace_kernel]
  refine ⟨q,fun i => (hq i).1,?_⟩
  have eb : (fun i => (finrank K (ker (q i)) : ℤ)) = (fun i => (finrank K (ker (s i)) : ℤ)) := by
    funext i
    rw [e i]
  rw [← eb]
  exact hm

end
end BiranII
