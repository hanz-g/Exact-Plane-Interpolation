import BiranIIMissingTop
import BiranIIHartogs
import BiranIITowards

/-! A rational section regular away from the exceptional fibres is
obtained by testing genuine affine stalks and ordinary projective
coordinates at infinity. -/
namespace BiranII
open LinearMap
noncomputable section
universe u
variable {K : Type u} [Field K] [CharZero K] {k : ℕ}

theorem regular_degree {N : ℕ} (c : Lower K N)
    (h : projectiveRegular k (planeValue c)) : degreeAtMost k (planeValue c) := by
  induction N with
  | zero => exact upgrade_value (Nat.zero_le _) c
  | succ d ih =>
    by_cases e : d ≤ k
    · exact upgrade_value (Nat.succ_le_succ e) c
    let b : Lower K d := fun i => c i.castSucc
    have eq : planeValue c = planeValue b := by
      funext p
      rw [planeValue,Fin.sum_univ_castSucc,missing_top (Nat.lt_of_not_ge e) h]
      have g : homValue (0 : Layer K d) p = 0 := (valueMap K d p).map_zero
      rw [g,add_zero]
      rfl
    rw [eq] at h ⊢
    exact ih b h

theorem projective_degree {f : K × K → K} (hf : finitePlane f) :
    projectiveRegular k f ↔ degreeAtMost k f := by
  obtain ⟨d,c,rfl⟩ := hf
  exact ⟨regular_degree c,full_chart _⟩

variable [Uncountable K] [IsAlgClosed K]
  {L ι : Type*} [Fintype ι] [Field L] [Algebra K L] [Algebra (planeRing K) L]
  [IsFractionRing (planeRing K) L] [IsScalarTower K (planeRing K) L]
  (q : ι → K × K)

def awayFromFibres (d : ℕ) (z : L) : Prop :=
  regularOutside q z ∧ ∀ a : planeRing K, algebraMap (planeRing K) L a = z →
    projectiveRegular d a.val

theorem fibre_complement (d : ℕ) (z : L) :
    awayFromFibres q d z ↔ towardsInfinity K d z := by
  rw [towards_iff]
  constructor
  · rintro ⟨h,h'⟩
    obtain ⟨f,rfl⟩ := (hartogs_plane q z).mp h
    exact ⟨f,(projective_degree f.property).mp (h' (toRing K f) rfl),rfl⟩
  rintro ⟨f,hf,rfl⟩
  refine ⟨(hartogs_plane _ _).mpr ⟨f,rfl⟩,?_⟩
  intro a ha
  have e : a = toRing K f := IsFractionRing.injective _ L ha
  rw [e]
  exact full_chart _ hf

end
end BiranII
