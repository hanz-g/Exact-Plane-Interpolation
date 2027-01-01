import EPIEllipticTateLineTestExtension

/-! Check the extension condition separately on each line. Independent linear combinations of the rows are allowed. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open PowerSeries LinearMap Scalar
open scoped TensorProduct Classical
variable {K S : Type*} [Field K] [Field S] [Algebra K S] {n : ℕ}
  {V : Type*} [AddCommGroup V] [Module K V]


def extendedLine (S : Type*) [Field S] [Algebra K S] (U : Submodule K (PowerSeries K)) :
    Submodule S (PowerSeries S) :=
  Submodule.span S (PowerSeries.map (algebraMap K S) '' (U : Set (PowerSeries K)))

def isolate (i : Fin (n+1)) : PowerSeries S →ₗ[S] Rows S n :=
  LinearMap.single S (fun _ => PowerSeries S) i

theorem one_line {U : Fin (n+1) → Submodule K (PowerSeries K)} (i : Fin (n+1))
    {z : PowerSeries S} (h : z ∈ extendedLine S (U i)) :
    isolate i z ∈ Submodule.span S (projected S ''
      (Submodule.pi Set.univ U : Set (Rows K n))) := by
  suffices extendedLine S (U i) ≤ Submodule.comap (isolate i)
      (Submodule.span S (projected S '' (Submodule.pi Set.univ U : Set (Rows K n)))) from this h
  apply Submodule.span_le.mpr
  rintro _ ⟨f,hf,rfl⟩
  apply Submodule.subset_span
  refine ⟨Pi.single i f,?_,?_⟩
  · intro j _
    by_cases w : j = i
    · subst j
      simpa only [Pi.single_eq_same] using hf
    rw [Pi.single_eq_of_ne w]
    exact (U j).zero_mem
  funext j
  by_cases w : j = i
  · subst j
    simp [projected,isolate]
  simp [projected,isolate,w]

theorem combine_lines {U : Fin (n+1) → Submodule K (PowerSeries K)} {z : Rows S n}
    (h : ∀ i, z i ∈ extendedLine S (U i)) :
    z ∈ Submodule.span S (projected S ''
      (Submodule.pi Set.univ U : Set (Rows K n))) := by
  have e : z = ∑ i, isolate i (z i) := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp [isolate]
    · intro i _ w
      simp [isolate,Pi.single_eq_of_ne (Ne.symm w)]
    · simp
  exact e.symm ▸ Submodule.sum_mem _ (fun i _ => one_line i (h i))

end
end EPI.Elliptic.TateLine
