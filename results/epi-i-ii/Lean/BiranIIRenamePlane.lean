import BiranIITransport

/-! Renaming the marked labels preserves the integer jet statement and
    the Euclidean size and unit direction. -/
namespace BiranII
open LinearMap
noncomputable section
variable {K ι κ : Type*} [Field K] (e : ι ≃ κ)

theorem rename_ker (n : κ → ℕ) (p : κ → K × K) (d : ℕ) :
    ker (atSites (n ∘ e) (p ∘ e) d) = ker (atSites n p d) := by
  ext v
  rw [mem_ker,mem_ker,funext_iff,funext_iff]
  constructor
  · intro h i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact h j
  · exact fun h j => h (e j)

variable [Fintype ι] [Fintype κ]

theorem rename_length (n : κ → ℕ) : jetLength (n ∘ e) = jetLength n :=
  Equiv.sum_comp e (fun j => tri (n j))

theorem rename_exact [CharZero K] (n : κ → ℕ) {d : ℕ} (h : genericExact K n d) :
    genericExact K (n ∘ e) d := by
  obtain ⟨p,hp⟩ := (generic_iff_one _ _).mp h
  apply generic_of_one _ (p ∘ e)
  rw [planeExact,planeDim,rename_ker,rename_length]
  exact hp

theorem rename_radius (x : κ → ℝ) : radius (x ∘ e) = radius x :=
  congrArg Real.sqrt (Equiv.sum_comp e (fun j => (x j)^2))

theorem rename_unit (x : κ → ℝ) : unitOrder (x ∘ e) = unitOrder x ∘ e := by
  funext i
  rw [unitOrder,rename_radius]
  rfl

theorem rename_sphere {x : κ → ℝ} (hx : x ∈ positiveSphere _) :
    x ∘ e ∈ positiveSphere _ :=
  ⟨fun i => hx.1 (e i),(rename_radius e x).trans hx.2⟩

end
end BiranII
