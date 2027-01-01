import EPI.MatchChoice

/-! Realization by actual initial jets of two vector-valued polynomials
per label, with a common direction subject to finitely many exclusions. -/
namespace EPI.Matching
open Finset Module LinearMap
noncomputable section
set_option autoImplicit false

variable {I : Type*} [DecidableEq I]

open Filter
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Fintype I] {x n m : I → ℕ}

abbrev Slots (x : I → ℕ) := Σ i, Fin (x i)

def combine (v : ∀ i, Fin (x i) → V) (s : Slots x) := v s.1 s.2

omit [DecidableEq I] in
theorem Fits.independent [FiniteDimensional K V] (v : ∀ i, Fin (x i) → V)
    (h : Fits (fun i => vectors K (v i)) x) :
    LinearIndependent K (combine v) := by
  have b := h univ
  rw [linearIndependent_iff_card_le_finrank_span]
  have t : Fintype.card (Slots x) = ∑ i, x i := by simp [Slots,Fintype.card_sigma]
  rw [t]
  refine b.trans (Submodule.finrank_mono ?_)
  refine iSup_le fun i => Submodule.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  exact Submodule.subset_span ⟨⟨i.val,j⟩,rfl⟩

variable [CharZero K] [FiniteDimensional K V] [FiniteDimensional K W]

omit [Fintype I] [DecidableEq I] in
theorem growth (v : ∀ i, Fin (n i) → V) (l : x ≤ n) :
    Grows (fun i => vectors K (v i)) (fun i t => vectors K (initial (v i) t (l i))) x :=
  fun i A => jet_growth (v i) (l i) A

def series (v : ∀ i, Fin (n i) → V) (l : x ≤ n) (p : I → K) :=
  combine (fun i => initial (v i) (p i) (l i))

theorem realize (v : ∀ i, Fin (n i) → V) (w : ∀ i, Fin (m i) → W)
    (lv : x ≤ n) (lw : x ≤ m)
    (hv : Fits (fun i => vectors K (v i)) x)
    (hw : Fits (fun i => vectors K (w i)) x)
    {G : I → K → Prop} (g : ∀ i, ∀ᶠ t in cofinite, G i t) :
    ∃ p : I → K, (∀ i, G i (p i)) ∧
      LinearIndependent K (series v lv p) ∧ LinearIndependent K (series w lw p) := by
  obtain ⟨p,h,u,t⟩ := choose_both hv hw (growth v lv) (growth w lw) g
  exact ⟨p,h,Fits.independent _ u,Fits.independent _ t⟩

end
end EPI.Matching
