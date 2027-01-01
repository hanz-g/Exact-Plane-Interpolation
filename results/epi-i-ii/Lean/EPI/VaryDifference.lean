import EPI.VaryConstant

/-! Subtract a matched constant frame at the moving normalization. Only the old rows must be small. The new rows merely have to vanish at the origin. -/
namespace EPI.Incidence.Coble.Deform
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge BiranII EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L S : Type*} [Field K] [Field L] [CommRing S] {π : Place S K L}
variable {x : Point K} {x' : Point L} {e : FieldOfDefinition →+* K}
variable {f p q j : R K} {f' p' q' j' : R L} {m n d : ℕ}

variable {a b : Rat K} {a' b' : Rat L}

variable {w r g y : Levels → R K} {w' r' g' y' : Levels → R L}
variable {A : Arc π} {φ : K →+* L} {df : R K}


theorem fixed_restrict (t : ∀ i, Planar x i.val (w i) (r i))
    (z : atNode x j = 0) (f : R K) (g : Levels → R K) (i) :
    profile x f r i = atNode x (fixedRows j f w g i) := by
  rw [profile_planar t,Function.comp_apply,fixedRows,map_sub,map_mul,z,zero_mul,sub_zero]

theorem rows_simple (l : ∀ i, w i ∈ markedIdeal (0,0) ^ 1) (f j : R K)
    (t : j ∈ markedIdeal (0,0) ^ 1) (u : f ∈ markedIdeal (0,0) ^ 1)
    (g : Levels → R K) (i) :
    fixedRows j f w g i ∈ markedIdeal (0,0) ^ 1 := by
  have s := congrFun (translated_map (eval (markCoordinate ((0,0) : K × K))) f w) i
  rw [mem_one.mp u,translated_zero,Function.comp_apply,Function.comp_apply] at s
  rw [mem_one,fixedRows,map_sub,map_mul,mem_one.mp t,zero_mul,sub_zero,s,mem_one.mp (l i)]

theorem shift_difference {r₀ y₀ : Levels → R K} (a : K)
    (o : Marked.Open x) (t : Contact (profile x f r₀)) (l : Small y₀)
    (h : ∀ i, profile x f r i = atNode x (y i)) (i) :
    Along (1+2*i.val) (profile x f (a • (r-r₀)) i - atNode x ((a • (y-y₀)) i)) := by
  rw [profile_smul,profile_sub,Pi.sub_apply,h,Pi.smul_apply,Pi.sub_apply,
    smul_eq_C_mul,map_mul,atNode_C,map_sub,← mul_sub,sub_sub_sub_cancel_left]
  simpa only [zero_add,Seam.scalar,RingHom.comp_apply] using (Along.regular (C a)).mul ((along_of_mem o (l i)).sub (t i))

theorem ratio_simple (a : K) (h : ∀ i, y i ∈ markedIdeal (0,0) ^ 1)
    (l : Small w) (i) : (a • (y-w)) i ∈ markedIdeal (0,0) ^ 1 :=
  by
    rw [Pi.smul_apply,Pi.sub_apply,smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (h i)
      (Ideal.pow_le_pow_right (by omega : 1 ≤ 1+2*i.val) (l i)))

end
end EPI.Incidence.Coble.Deform
