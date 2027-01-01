import EPI.NestedJets

/-! Conservation of every matching row under the same shift. These
relations compare arbitrary lists, including selected independent columns. -/
namespace EPI.Roster.Five
open EPI.Sextic EPI.Sextic.Sample EPI.Roster.Rect Matrix Module LinearMap
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩
variable {n H L w : ℕ} {u : ℤ}

theorem fac_shift (u : ℤ) (w : ℕ) (i : Fin 2) (s : Bool) (d k : ℕ) :
    fac u (w+1) i s (d+2) k = fac u w i s d k := by
  have n : ∀ i s, (anchor i s : F) ≠ 0 := by decide +kernel
  simp only [fac,pre,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,anchors.1,
    Nat.mul_add,mul_one,pow_add,inv_pow]
  have nz : (anchor i s : F)^2 ≠ 0 := pow_ne_zero _ (n i s)
  have nz₀ := n i s
  field_simp

theorem constant_shift (H : ℕ) (u : ℤ) (w : ℕ) (i : Fin 2) (k : ℕ) (a : Tag) :
    testEntry H u (w+1) (shiftTag 1 a).1 (shiftTag 1 a).2 (.matchAt i k) =
    testEntry H u w a.1 a.2 (.matchAt i k) := by
  simp only [testEntry,shiftTag,show a.1+2*(a.2+1) = a.1+2*a.2+2 by omega,fac_shift]

def sub (H : ℕ) (u : ℤ) (L w : ℕ) (a : Fin n → Tag) : Matrix (Index u L) (Fin n) F :=
  .of fun r j => testEntry H u w (a j).1 (a j).2 (testAt (u := u) r)

theorem kernel_jets {a : Fin n → Tag} {v : Fin n → F} (h : sub H u L w a *ᵥ v = 0) :
    jetGood u.toNat a v := by
  intro i s r l hl
  obtain ⟨e,he⟩ := List.mem_iff_get.mp (has_opposite (L := L) hl i s)
  have z := congrFun h (.inl e)
  simp only [mulVec_apply_eq_sum,sub,of_apply,testAt,he,testEntry,Pi.zero_apply] at z
  exact z

theorem kernel_step {a : Fin n → Tag} {v : Fin n → F} (h : sub H u L w a *ᵥ v = 0) :
    sub H u L (w+1) (shiftTag 1 ∘ a) *ᵥ v = 0 := by
  have g := (kernel_jets h).shift
  funext r
  have e := congrFun h r
  simp only [mulVec_apply_eq_sum,sub,of_apply,Pi.zero_apply] at e ⊢
  have ok : match testAt (u := u) r with
    | .opposite _ _ v j => j < u.toNat-2*v
    | .matchAt _ k => k ≤ L := by
    cases r with
    | inl a =>
      rw [testAt]
      have ht := List.get_mem (tests u.toNat L) a
      generalize (tests u.toNat L).get a = b at ht ⊢
      cases b <;> exact valid_test _ ht
    | inr i => exact Nat.zero_le _
  generalize testAt (u := u) r = z at *
  cases z with
  | opposite i s r l => exact g i s r l ok
  | matchAt i k =>
    simp only [Function.comp_apply,constant_shift]
    exact e

theorem kernel_shift (δ : ℕ) {a : Fin n → Tag} {v : Fin n → F}
    (h : sub H u L w a *ᵥ v = 0) :
    sub H u L (w+δ) (shiftTag δ ∘ a) *ᵥ v = 0 := by
  induction δ with
  | zero => exact h
  | succ δ ih =>
    have e : shiftTag (δ+1) ∘ a = shiftTag 1 ∘ (shiftTag δ ∘ a) := by
      funext i
      simp only [Function.comp_apply,shiftTag,Nat.add_assoc]
    rw [e]
    exact kernel_step ih

end
end EPI.Roster.Five
