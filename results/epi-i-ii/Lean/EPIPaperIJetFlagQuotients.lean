import EPIPaperIIntrinsicJetFlags

/-! Locally the next profile is obtained by adding one coefficient
in the last prescribed ideal. The projection is surjective on stalks.
Surjectivity on global sections is neither assumed nor concluded. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
variable {A B : Type*} [CommRing A] [CommRing B]
variable {x y t d g : A} {p q w u a b : ℕ} {ρ : A →+* B}

variable {m : ℕ}

def appendZero (v : Fin m → A) : Fin (m+1) → A := Fin.snoc v 0

theorem shift_append (c z : A) (v : Fin m → A) :
    shift c z (appendZero v) = appendZero (shift c z v) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [shift_last]
    simp [appendZero]
  · rw [shift,Fin.sum_univ_castSucc]
    simp only [appendZero,Fin.snoc_castSucc,Fin.snoc_last,Fin.val_castSucc,zero_mul,add_zero,shift]

theorem append_filtered (I : ℕ → Ideal A) (v : Fin (m+1) → A) :
    appendZero v ∈ filtered I (m+1) ↔ v ∈ filtered I m := by
  constructor
  · intro h i
    simpa only [appendZero,Fin.snoc_castSucc,Fin.val_castSucc] using h i.castSucc
  · intro h i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [appendZero,Fin.snoc_last,Fin.val_last] using (I (m+1)).zero_mem
    · simpa only [appendZero,Fin.snoc_castSucc,Fin.val_castSucc] using h j

theorem top_kernel (I : ℕ → Ideal A) (v : Fin (m+2) → A) :
    v ∈ filtered I (m+1) ∧ v (Fin.last (m+1)) = 0 ↔
      ∃ u ∈ filtered I m, appendZero u = v := by
  constructor
  · rintro ⟨h,z⟩
    have l : appendZero (Fin.init v) = v := by
      unfold appendZero
      rw [← z,Fin.snoc_init_self]
    exact ⟨Fin.init v,(append_filtered I _).mp (by rw [l]; exact h),l⟩
  · rintro ⟨u,h,rfl⟩
    exact ⟨(append_filtered I _).mpr h,by simp [appendZero]⟩

theorem top_image (I : ℕ → Ideal A) (m : ℕ) (r : A) :
    (∃ v ∈ filtered I m, v (Fin.last m) = r) ↔ r ∈ I m := by
  constructor
  · rintro ⟨v,h,rfl⟩
    exact h (Fin.last m)
  · intro h
    refine ⟨Fin.snoc (fun _ => 0) r,?_,Fin.snoc_last _ _⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last,Fin.val_last] using h
    · simp only [Fin.snoc_castSucc,Ideal.zero_mem]

def profileIdeals (y : A) (q p a b : ℕ) (i : ℕ) : Ideal A :=
  Ideal.span {y^order q p a b i}

theorem profile_descends (y : A) (q p a b : ℕ) :
    Antitone (profileIdeals y q p a b) :=
  fun _ _ e => Ideal.span_singleton_le_span_singleton.mpr
    (pow_dvd_pow y (mono_order p q a b e))

theorem Parameter.flag [IsDomain A] [IsDomain B] (P : Parameter ρ t) (hx : ρ x ≠ 0)
    (hq : 0 < q) (hg : g ∈ initialWeightIdeal x t q w) :
    g ∈ allowed x y t q p a b w ↔
    P.coordinates hx w hq (classOf hg) ∈ filtered
      (profileIdeals (Ideal.Quotient.mk (baseCurve x t) y) q p a b) (w/q) := by
  rw [P.allowed_iff hx hq hg]
  exact forall_congr' (fun _ => Ideal.mem_span_singleton.symm)

end
end EPI.Incidence.Coble.TwoWeights
