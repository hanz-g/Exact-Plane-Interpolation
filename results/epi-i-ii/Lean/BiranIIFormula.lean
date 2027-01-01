import BiranIISimultaneous
import BiranIIDefects

/-! Identify the recursive budget precisely with the defect
    formula (3.1). No restriction on k relative to the masses. -/
namespace BiranII
open Module
noncomputable section
variable {K A V U ι : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup V] [Module K V] {J : ι → Type*} [Fintype ι] [DecidableEq ι]
  (ev : U → A →ₐ[K] K) (C : V →ₗ[K] A) (u : ι → U) (k : ι → ℕ)

def outerFace (I : Finset ι) : ℤ :=
  finrank K (fatAtMany ev C (fun i => if i ∈ I then k i + 1 else k i) u)

theorem face_count (I : Finset ι) :
    (finrank K (faceSpace (fun i => fatAt ev C (u i) (k i))
       (fun i => fatAt ev C (u i) (k i+1)) I ⊤ Finset.univ) : ℤ) = outerFace ev C u k I := by
  unfold outerFace
  apply congrArg (fun S : Submodule K V => (finrank K S : ℤ))
  rw [faceSpace,top_inf_eq]
  ext v
  rw [mem_common,mem_fatAtMany]
  simp only [Finset.mem_univ,forall_const]
  apply forall_congr'
  intro i
  split <;> rfl

variable [∀ i, Fintype (J i)] (n : ∀ i, J i → ℕ) (p : ∀ i, J i → K × K)

def defectValue : Finset ι → ℤ := defects (outerFace ev C u k)
  (fun i => (jetLength (n i) : ℤ) - tri (k i))
  (fun i => planeDim (n i) (p i) (k i))
  (fun i => bubbleExcess (n i) (p i) (k i))

theorem budget_formula (t : ℤ) :
    replacementBudget ev C u n p k t ↔ ∀ I, defectValue ev C u k n p I ≤ t := by
  simp only [replacementBudget,faceBudget,Finset.subset_univ,forall_true_left,
    face_count,leftCharge,defectValue,defects,corner,Finset.sum_sub_distrib]
  apply forall_congr'
  intro I
  omega

end
end BiranII
