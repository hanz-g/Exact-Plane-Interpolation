import EPIPaperICommonNormalDirectionsCotangent093

/-! I, 2.6. The log kernel of simultaneous conormal transport. -/

namespace EPI.Incidence.NormalDirections
noncomputable section
set_option autoImplicit false
open TrivSqZeroExt
open scoped DualNumber
variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

section
/-! I, 2.6. Preserving the reduced divisor and preserving its components. -/
variable {J : Type*} (x : J → A) (D : Derivation k A A)

theorem product_log (s : Finset J) (h : ∀ i ∈ s, x i ∣ D (x i)) :
    (∏ i ∈ s, x i) ∣ D (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,D.leibniz,smul_eq_mul,smul_eq_mul]
    exact dvd_add (mul_dvd_mul_left _ (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))
      (mul_comm (x i) _ ▸ mul_dvd_mul_left _ (h i (Finset.mem_insert_self _ _)))

/-- For distinct prime divisors preserving the union is equivalent to
preserving each component. No assumption on the characteristic is needed. -/
theorem log_of_product [Fintype J] (hp : ∀ j, (equationIdeal (x j)).IsPrime)
    (hne : ∀ i j, i ≠ j → x i ∉ equationIdeal (x j)) :
    D ∈ LinearMap.ker (projection k x) ↔
      (∏ i, x i) ∣ D (∏ i, x i) := by
  classical
  constructor
  · intro h
    exact product_log x D _ (fun i _ =>
      Ideal.mem_span_singleton.mp ((logarithmic_kernel x D).mp h i _ (Ideal.subset_span rfl)))
  · intro h
    rw [LinearMap.mem_ker]
    funext j
    change onCurve (x j) (D (x j)) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    let p := equationIdeal (x j)
    have : p.IsPrime := hp j
    let s := Finset.univ.erase j
    have hrest : ∏ i ∈ s, x i ∉ p := by
      rw [Ideal.IsPrime.prod_mem_iff]
      rintro ⟨i,hi,hx⟩
      exact hne i j (Finset.mem_erase.mp hi).1 hx
    rw [← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ j)] at h
    have q := Ideal.mem_span_singleton.mpr ((dvd_mul_right (x j) _).trans h)
    rw [D.leibniz,smul_eq_mul,smul_eq_mul] at q
    have m := Ideal.sub_mem p q
      (Ideal.mem_span_singleton.mpr (dvd_mul_right (x j) (D (∏ i ∈ s, x i))))
    rw [add_sub_cancel_left] at m
    exact ((hp j).mem_or_mem m).resolve_left hrest
end

section
/-! I, 2.6. Recovering a transition from its vector field. -/
variable (D : Derivation k A A)

/-- Change of splitting associated with a vector field. -/
def changeChart : DualNumber A →ₐ[k] DualNumber A where
  toFun z := z + inr (D (fst z))
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by simp [add_smul,add_add_add_comm]
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · simp
    · simp only [snd_add,DualNumber.snd_mul,fst_add,fst_mul,fst_inr,snd_inr,add_zero,
        D.leibniz,smul_eq_mul]
      ring
  commutes' r := by
    change inl (algebraMap k A r) + inr (D (fst (inl (algebraMap k A r)))) =
      (inl (algebraMap k A r) : DualNumber A)
    simp

theorem change_central (z : DualNumber A) :
    fst (changeChart D z) = fst z := by simp [changeChart]

theorem change_base : changeChart D ε = ε := by simp [changeChart]

theorem change_derivation : transitionDerivation (changeChart D) (change_central D) = D := by
  ext r
  change snd (changeChart D (inl r)) = _
  simp [changeChart]

theorem change_comp (E : Derivation k A A) :
    (changeChart D).comp (changeChart E) = changeChart (D + E) := by
  apply AlgHom.ext
  intro z
  change changeChart D (changeChart E z) = _
  apply TrivSqZeroExt.ext <;> simp [changeChart,add_left_comm,add_comm]

theorem change_recovers (g : DualNumber A →ₐ[k] DualNumber A)
    (h : ∀ z, fst (g z) = fst z) (e : g ε = ε) :
    changeChart (transitionDerivation g h) = g := by
  apply AlgHom.ext
  intro z
  apply TrivSqZeroExt.ext
  · exact (change_central _ _).trans (h z).symm
  · rw [transition_value g h e]
    exact transition_value (changeChart _) (change_central _) (change_base _) z |>.trans
      (by rw [change_derivation])
end

section
/-! I, 2.6. Exact sequence of actual entries on normal crossing charts. -/
variable {J H : Type*} (x : J → A) (D : Derivation k A A)

/-- The actual two ends of the row are kept fixed. -/
def HasEntries (q : (j : J) → A ⧸ equationIdeal (x j)) : Prop :=
  ∀ j,
    let t := splitConormal (x j)
      ((equationIdeal (x j)).toCotangent ⟨x j, Ideal.subset_span rfl⟩)
    transportConormal (x j) (changeChart D) (change_central D) t =
      t + verticalInclusion (x j) (q j)

theorem entries_iff (q : (j : J) → A ⧸ equationIdeal (x j)) :
    HasEntries x D q ↔ projection k x D = q := by
  rw [funext_iff]
  apply forall_congr'
  intro j
  have h := read_extension (x j) (changeChart D) (change_central D) (q j)
  dsimp only at h
  rw [change_derivation] at h
  exact h

theorem simultaneous_entries (b : Module.Basis H A (KaehlerDifferential k A))
    (e : J ↪ H) (h : ∀ j, KaehlerDifferential.D k A (x j) = b (e j))
    (q : (j : J) → A ⧸ equationIdeal (x j)) :
    ∃ E : Derivation k A A, HasEntries x E q := by
  obtain ⟨E,hE⟩ := projection_surjective x b e h q
  exact ⟨E,(entries_iff x E q).mpr hE⟩

theorem difference_log (E : Derivation k A A)
    (q t : (j : J) → A ⧸ equationIdeal (x j))
    (hd : HasEntries x D q) (he : HasEntries x E t) :
    q = t ↔ PreservesComponents x (D - E) := by
  rw [← logarithmic_kernel,LinearMap.mem_ker,map_sub,(entries_iff _ _ _).mp hd,
    (entries_iff _ _ _).mp he,sub_eq_zero]
end

end
end EPI.Incidence.NormalDirections
