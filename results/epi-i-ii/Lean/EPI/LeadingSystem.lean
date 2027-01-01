import EPI.LeadingProduct

/-! The degree filtration and its exact associated graded sequence at any finite list of marked points. -/
namespace EPI.Leading
open EPIOneMarkedRees EPI.PolynomialJet BiranII
open MvPolynomial Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {m n : ℕ} {f g : R K}

variable {ι : Type*} (w : ι → ℕ) (p : ι → K × K)

def filtered (k : ℕ) : Submodule K (R K) :=
  (ker (atSites w p k)).map (polynomial K k)

instance finite_filtered (k : ℕ) : Module.Finite K (filtered w p k) := by
  unfold filtered
  infer_instance

theorem filtered_rank (k : ℕ) : finrank K (filtered w p k) = planeDim w p k :=
  (Submodule.equivMapOfInjective _ (polynomial_injective K k) _).finrank_eq.symm

theorem filtered_zero : filtered w p 0 = ⊥ := by
  refine eq_bot_iff.mpr ?_
  rintro _ ⟨c,_,rfl⟩
  have z : c = 0 := by funext i;exact Fin.elim0 i
  rw [z,map_zero]
  exact Submodule.zero_mem _

theorem filtered_step (k : ℕ) : filtered w p (k+1) = system w p k :=
  image_system w p k

theorem mem_filtered (k : ℕ) (f : R K) :
    f ∈ filtered w p k ↔ (f = 0 ∨ f.totalDegree < k) ∧ ∀ i, f ∈ markedIdeal (p i) ^ w i := by
  cases k with
  | zero =>
    rw [filtered_zero,Submodule.mem_bot]
    constructor
    · rintro rfl
      exact ⟨Or.inl rfl,fun _ => zero_mem _⟩
    · rintro ⟨h,_⟩
      exact h.resolve_right (Nat.not_lt_zero _)
  | succ k =>
    rw [filtered_step,mem_system]
    simp only [Nat.lt_succ_iff]
    constructor
    · exact fun h => ⟨Or.inr h.1,h.2⟩
    · rintro ⟨rfl|hd,h⟩
      · exact ⟨by simp,h⟩
      · exact ⟨hd,h⟩

def symbol (k : ℕ) : Submodule K (R K) := (filtered w p (k+1)).map (top k)

instance finite_symbol (k : ℕ) : Module.Finite K (symbol w p k) := by
  unfold symbol
  infer_instance

theorem mem_symbol (k : ℕ) (f : R K) :
    f ∈ symbol w p k ↔ ∃ g : R K, g.totalDegree ≤ k ∧
      (∀ i, g ∈ markedIdeal (p i) ^ w i) ∧ top k g = f := by
  rw [symbol,filtered_step,Submodule.mem_map]
  simp only [mem_system,and_assoc]

theorem symbol_le (k : ℕ) : symbol w p k ≤ forms K k := by
  rintro _ ⟨f,_,rfl⟩
  exact homogeneousComponent_mem _ _

theorem kernel_eq (k : ℕ) :
    (ker ((top k).domRestrict (filtered w p (k+1)))).map (filtered w p (k+1)).subtype =
    filtered w p k := by
  ext g
  rw [mem_filtered]
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hx' := (mem_system w p k x.val).mp ((SetLike.ext_iff.mp (filtered_step w p k) x.val).mp x.property)
    exact ⟨(vanish hx'.1).mp (mem_ker.mp hx),hx'.2⟩
  · rintro ⟨hd,hg⟩
    have hn : g.totalDegree ≤ k := by
      rcases hd with rfl|h
      · simp
      · exact h.le
    exact ⟨⟨g,(filtered_step w p k).symm ▸ (mem_system ..).mpr ⟨hn,hg⟩⟩,
      mem_ker.mpr ((vanish hn).mpr hd),rfl⟩

theorem graded (k : ℕ) :
    finrank K (symbol w p k) + planeDim w p k = planeDim w p (k+1) := by
  let F := filtered w p (k+1)
  let A := (top k).domRestrict F
  have h := finrank_range_add_finrank_ker A
  rw [(Submodule.equivMapOfInjective F.subtype F.subtype_injective (ker A)).finrank_eq] at h
  unfold A F at h
  rw [kernel_eq,range_domRestrict,filtered_rank,filtered_rank] at h
  exact h

end
end EPI.Leading
