import EPI.RotationArc
import EPI.MomentMatching

/-! A translated rotation count from a perturbed grid. The witness may use any permutation and integer lifts. The argument also covers coincident phases. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset

def hits (k : ℕ) (c w t : ℝ) :=
  #{i ∈ range k | Int.fract (c+w*(i:ℕ)) ≤ t}

def Spread (k : ℕ) (w E : ℝ) : Prop :=
  ∃ (f g : ℕ → ℕ) (L : ℝ), (range k).image f = range k ∧
    ∀ j, j < k → L ≤ k*(w*f j-g j)-j ∧ k*(w*f j-g j)-j ≤ L+E

def residue (k : ℕ) (z : ℤ) := (z%(k:ℤ)).toNat

variable {x y E w : ℝ} {k : ℕ}

theorem residue_lt (p : 0 < k) (z : ℤ) : residue k z < k := by
  have h := Int.emod_lt_of_pos z (show (0:ℤ)<k by omega)
  unfold residue
  omega

theorem residue_inj (e : y-x ≤ k) : Set.InjOn (residue k) ↑(Ico ⌈x⌉ ⌈y⌉) := by
  intro a ha b hb q
  have v : ⌈y⌉ ≤ ⌈x⌉+(k:ℤ) := by
    rw [Int.ceil_le]; push_cast; linarith only [e,Int.le_ceil x]
  obtain ⟨a₁,a₂⟩ := mem_Ico.mp ha
  obtain ⟨b₁,b₂⟩ := mem_Ico.mp hb
  have n : (k:ℤ) ≠ 0 := by omega
  have i := Int.emod_nonneg a n
  have j := Int.emod_nonneg b n
  unfold residue at q
  have m : a ≡ b [ZMOD (k:ℤ)] := show a % (k:ℤ) = b % (k:ℤ) by omega
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.modEq_iff_dvd.mp m) (by omega)
  omega

theorem residue_eq (p : 0 < k) (z : ℤ) :
    (residue k z:ℝ)+k*(((z/(k:ℤ)):ℤ):ℝ) = z := by
  have g : ((residue k z:ℕ):ℤ) + k*(z/(k:ℤ)) = z := by
    rw [residue,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),Int.emod_add_mul_ediv]
  have v := congrArg (fun x : ℤ => (x:ℝ)) g
  push_cast at v
  exact v

theorem Spread.bound (h : Spread k w E) (p : 0 < k) (v : 0 ≤ E)
    (c t : ℝ) (r : t ≤ 1) :
    k*t-E-1 ≤ (hits k c w t:ℝ) := by
  obtain ⟨f,g,L,q,u⟩ := h
  let x : ℝ := -(k:ℝ)*c-L
  let y : ℝ := k*t-k*c-L-E
  have b : y-x ≤ k := by
    unfold x y
    linarith only [mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) k),v]
  have a : (0:ℝ) < k := by exact_mod_cast p
  have j : Set.InjOn f ↑(range k) := card_image_iff.mp (congrArg card q)
  have n : #(Ico ⌈x⌉ ⌈y⌉) ≤ hits k c w t := by
    unfold hits
    apply card_le_card_of_injOn (fun z => f (residue k z))
    · intro z e
      obtain ⟨i,l⟩ := mem_Ico.mp e
      have xz := Int.ceil_le.mp i
      have zy := Int.lt_ceil.mp l
      unfold x at xz
      unfold y at zy
      have h := residue_eq p z
      have ⟨b₁,b₂⟩ := u _ (residue_lt p z)
      refine mem_filter.mpr ⟨q ▸ mem_image_of_mem f (mem_range.mpr (residue_lt p z)),?_⟩
      let m : ℤ := z/k-g (residue k z)
      let Y := c+w*f (residue k z)+(m:ℝ)
      have l' : 0 ≤ Y := by
        apply nonneg_of_mul_nonneg_right _ a
        unfold Y m
        push_cast
        linarith only [xz,h,b₁]
      have i' : Y < t := by
        apply (mul_lt_mul_iff_right₀ a).mp
        unfold Y m
        push_cast
        linarith only [zy,h,b₂]
      rw [← Int.fract_add_intCast _ m]
      exact (Int.fract_eq_self.mpr ⟨l',i'.trans_le r⟩).le.trans i'.le
    intro z i z' i' h'
    exact residue_inj b i i' (j (mem_range.mpr (residue_lt p z))
      (mem_range.mpr (residue_lt p z')) h')
  rw [Int.card_Ico] at n
  have l : (⌈y⌉:ℝ)-⌈x⌉ ≤ (hits k c w t:ℝ) := by
    exact_mod_cast (show ⌈y⌉-⌈x⌉ ≤ (hits k c w t:ℤ) by omega)
  have i := Int.le_ceil y
  have j := Int.ceil_lt_add_one x
  unfold x y at *
  linarith only [i,j,l]

end
end EPI.Moment.Rotation
