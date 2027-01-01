import EPIPaperIAllowedCoordinates
import EPIPaperITwoSymbolSaturation

/-! The profile at any layer is the projected joint ideal.
At a predecessor the other ideal can be made one step stricter
when the reference exponents have no interior tie. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
variable {A B : Type*} [CommRing A] [CommRing B]
variable {x y t g : A} {p q w u m r : ℕ} {ρ : A →+* B}
variable {a b h j k : ℕ}

def NoTie (q p a b : ℕ) : Prop :=
  ∀ h j : ℕ, h < a → j < b → q*(a-h) ≠ p*(b-j)

theorem noTie_of_denominator (cop : p.Coprime q) (big : b < q) :
    NoTie q p a b := by
  intro h j _ hj e
  have d : q ∣ p*(b-j) := ⟨_,e.symm⟩
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hj) (cop.symm.dvd_of_dvd_mul_left d)
  omega

theorem NoTie.symm (e : NoTie q p a b) : NoTie p q b a :=
  fun h j ha hb v => e j h hb ha v.symm

theorem order_lower :
    p*b ≤ p*order q p a b h + q*(a-h) := by
  have h₁ : b ≤ order q p a b h + q*(a-h)/p := by unfold order;omega
  have h₂ := Nat.mul_le_mul_left p h₁
  rw [Nat.mul_add] at h₂
  exact h₂.trans (Nat.add_le_add_left (Nat.mul_div_le _ _) _)

theorem allowed_eq (x y t : A) (hq : 0 < q) (hp : 0 < p) (hw : w ≤ q*a) :
    allowed x y t q p a b w =
      initialWeightIdeal x t q (w+1) ⊔ joint x y t q p w (p*b-(q*a-w)) := by
  apply le_antisymm
  · refine sup_le_sup_left ?_ _
    apply Ideal.span_le.mpr
    rintro _ ⟨i,k,e,rfl⟩
    have hi : i ≤ a := Nat.le_of_mul_le_mul_left (by omega : q*i ≤ q*a) hq
    have v := order_lower (q:=q) (a:=a) (b:=b) (h:=i) (p:=p)
    rw [Nat.mul_sub] at v
    exact mem_joint _ _ _ _ _ _ _ _ _ _ e.ge (by omega)
  · exact sup_le le_sup_left (joint_le_allowed _ _ _ hq hp hw (by omega))

theorem predecessor_eq (x y t : A) (hq : 0 < q) (hp : 0 < p)
    (ha : 0 < a) (nt : NoTie q p a b) :
    allowed x y t q p a b (q*a-1) =
      initialWeightIdeal x t q (q*a) ⊔ joint x y t q p (q*a-1) (p*b) := by
  have pos := Nat.mul_pos hq ha
  apply le_antisymm
  · unfold allowed
    rw [Nat.sub_add_cancel pos]
    refine sup_le_sup_left ?_ _
    apply Ideal.span_le.mpr
    rintro _ ⟨i,k,e,rfl⟩
    have hi := Nat.lt_of_mul_lt_mul_left (by omega : q*i < q*a)
    have v := order_lower (q:=q) (a:=a) (b:=b) (h:=i) (p:=p)
    rw [Nat.mul_sub] at v
    apply mem_joint _ _ _ _ _ _ _ _ _ _ e.ge
    by_contra! n
    have hj := Nat.lt_of_mul_lt_mul_left (by omega : p*order q p a b i < p*b)
    apply nt i _ hi hj
    rw [Nat.mul_sub,Nat.mul_sub]
    omega
  · refine sup_le ?_ (joint_le_allowed _ _ _ hq hp (Nat.sub_le _ _) (by omega))
    exact (monotone_weight _ _ _ (by omega : q*a-1+1 ≤ q*a)).trans le_sup_left

end
end EPI.Incidence.Coble.TwoWeights
