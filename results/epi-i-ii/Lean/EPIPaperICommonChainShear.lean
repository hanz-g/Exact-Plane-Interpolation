import EPIPaperICommonChainPoleFlags
import EPIPaperICommonSymmetricSaturatedEvaluate

/-! A single determinant-one shear replaces both sheet exchanges on the actual symmetric modules. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open Polynomial Finset
universe u
variable {R : Type u} [CommRing R] {x y u v t : R} {i j m n : ℕ}

section
/-! The coefficient action is exactly the change of basis on the actual homogeneous submodule. -/
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open Module
variable {V : ModuleCat.{u} R} {B D : Basis Bool R V} {a b : Fin (n+1) → R}

theorem form_coeff (a : Fin (n+1) → R) (i : Fin (n+1)) :
    (form C 1 X a).coeff i.val = a i := by
  simp only [form,one_pow,mul_one,finsetSum_coeff,coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact ite_eq_right (fun h => hji (Fin.ext h.symm))
  simp

theorem read_linear (D : Basis Bool R V) (u v : R) :
    substPair D 1 (X:R[X]) (SymmetricAlgebra.ι R V (u • D false + v • D true)) =
      C u+C v*X := by
  simp only [map_add,map_smul,Algebra.smul_def,map_mul,AlgHom.commutes,
    substPair_basis,Bool.false_eq_true,ite_false,ite_true,mul_one]
  rfl

theorem frame_read (h : write B n a = write D n b)
    (h₀ : B false = u • D false + v • D true) (h₁ : B true = x • D false + y • D true) :
    b = act u v x y a := by
  have e := substPair_value D (1:R[X]) X b
  rw [← h,write_val,h₀,h₁] at e
  simp only [form,map_sum,map_mul,map_pow,AlgHom.commutes,read_linear] at e
  have t : form C 1 X b = binary u v x y a := e.symm
  funext i
  rw [act,← t,form_coeff]
end

section
/-! A frame preserving the high line in the fibre preserves the whole weighted module in both directions. -/
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open Module
variable {V : ModuleCat.{u} R} {B D : Basis Bool R V} {a b : Fin (n+1) → R}

structure Move (B D : Basis Bool R V) (u v x y : R) : Prop where
  low : B false = u • D false + v • D true
  high : B true = x • D false + y • D true

theorem Move.inverse (h : Move B D u v x y) {d : R} (hd : d*(u*y-v*x)=1) :
    Move D B (d*y) (-(d*v)) (-(d*x)) (d*u) := by
  constructor
  · rw [h.low,h.high]
    calc
      _ = (d*(u*y-v*x)) • D false := by rw [hd,one_smul]
      _ = _ := by module
  rw [h.low,h.high]
  calc
    _ = (d*(u*y-v*x)) • D true := by rw [hd,one_smul]
    _ = _ := by module

theorem Move.transfers [IsDomain R] (h : Move B D u v x y)
    (hc : write B n a = write D n b) (ht : t ≠ 0) (hx : t ∣ x)
    {z s : ℚ} (hs : 0<s) (hu : s<1) {d : R} (hd : d*(u*y-v*x)=1) (H : ℤ) :
    Allowed t H z s a ↔ Allowed t H z s b := by
  have g := h.inverse hd
  constructor
  · intro ha
    rw [frame_read hc h.low h.high]
    exact ha.map ht hs hu u v y hx
  intro hb
  rw [frame_read hc.symm g.low g.high]
  exact hb.map ht hs hu _ _ _ (dvd_neg.mpr (dvd_mul_of_dvd_right hx _))

theorem Move.leading [IsDomain R] (h : Move B D u v x y)
    (hc : write B n a = write D n b) (ht : t ≠ 0) (hx : t ∣ x)
    {z s : ℚ} (hs : 0<s) (hu : s<1) {H : ℤ} (ha : Allowed t H z s a)
    (i : Fin (n+1)) (hh : ⌊ramp z s i.val⌋ ≤ H)
    (he : ramp z s i.val = (⌊ramp z s i.val⌋:ℚ)) :
    t^(loss H z s i.val+1) ∣ b i - a i*(y^i.val*u^(n-i.val)) := by
  rw [frame_read hc h.low h.high]
  exact ha.leading ht hs hu _ _ _ hx _ hh he
end

section
/-! Reordering the two generators reverses the column index, including both end columns. -/
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open Module
variable {V : ModuleCat.{u} R} {B D : Basis Bool R V} {a b : Fin (n+1) → R}

def flipB (D : Basis Bool R V) := D.reindex (Equiv.swap false true)

theorem flipB_zero (D : Basis Bool R V) : flipB D false = D true := by
  simp [flipB]

theorem flipB_one (D : Basis Bool R V) : flipB D true = D false := by
  simp [flipB]

theorem reversed (D : Basis Bool R V) (a : Fin (n+1) → R) :
    write (flipB D) n (a ∘ Fin.rev) = write D n a := by
  apply Subtype.ext
  rw [write_val,write_val,flipB_zero,flipB_one]
  unfold form
  conv_rhs => rw [← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply,Fin.revPerm_apply]
  rw [show i.rev.val=n-i.val by rw [Fin.val_rev]; omega,
    Nat.sub_sub_self (by omega)]
  rw [mul_comm (_ ^ i.val) (_ ^ (n-i.val))]

theorem reverse_move (h : Move B D u v x y) :
    Move (flipB B) (flipB D) y x v u := by
  constructor
  · rw [flipB_zero,flipB_zero,flipB_one,h.high,add_comm]
  rw [flipB_one,flipB_zero,flipB_one,h.low,add_comm]
end

section
/-! A single additive shear with determinant one fixes the distinguished direction. -/
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open Module
variable {V : ModuleCat.{u} R} {B D : Basis Bool R V} {a b : Fin (n+1) → R}

def shear (D : Basis Bool R V) (r : R) : V →ₗ[R] V :=
  D.constr R (fun i => D i + r • (D false-D true))

theorem shear_col (D : Basis Bool R V) (r : R) (i : Bool) :
    shear D r (D i) = D i + r • (D false-D true) := by
  rw [shear,Basis.constr_basis]

theorem shear_direction (D : Basis Bool R V) (r : R) :
    shear D r (D true-D false) = D true-D false := by
  rw [map_sub,shear_col,shear_col,add_sub_add_right_eq_sub]

theorem shear_add (D : Basis Bool R V) (q r : R) :
    (shear D q).comp (shear D r) = shear D (q+r) := by
  apply D.ext
  intro i
  rw [LinearMap.comp_apply,shear_col,map_add,map_smul,map_sub,shear_col,shear_col,shear_col,
    add_sub_add_right_eq_sub,shear_col,add_smul,add_assoc]

theorem shear_zero (D : Basis Bool R V) : shear D 0 = LinearMap.id := by
  apply D.ext
  intro i
  rw [shear_col,zero_smul,add_zero,LinearMap.id_apply]

def shearEquiv (D : Basis Bool R V) (r : R) : V ≃ₗ[R] V where
  toLinearMap := shear D r
  invFun := shear D (-r)
  left_inv x := by
    change ((shear D (-r)).comp (shear D r)) x = _
    rw [shear_add,neg_add_cancel,shear_zero,LinearMap.id_apply]
  right_inv x := by
    change ((shear D r).comp (shear D (-r))) x = _
    rw [shear_add,add_neg_cancel,shear_zero,LinearMap.id_apply]

def moved (D : Basis Bool R V) (r : R) := D.map (shearEquiv D r)

theorem moved_eq (D : Basis Bool R V) (r : R) :
    Move (moved D r) D (1+r) (-r) r (1-r) := by
  constructor <;> rw [moved,Basis.map_apply] <;>
    change shear D r (D _) = _ <;> rw [shear_col] <;> module

theorem moved_direction (D : Basis Bool R V) (r : R) :
    moved D r true - moved D r false = D true - D false := by
  rw [moved,Basis.map_apply,Basis.map_apply,← map_sub]
  exact shear_direction D r
end

section
/-! The four flags in one frame. Both exchanged ends use the same local involution after ordering by weight. -/
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open Module
variable {V : ModuleCat.{u} R} {B D : Basis Bool R V} {a b : Fin (n+1) → R}

theorem moved_end2 (D : Basis Bool R V) (r : R) :
    Move (moved D r) (flipB D) ((1-r)-1) (2-(1-r)) (1-r) (1-(1-r)) := by
  constructor
  · rw [flipB_zero,flipB_one,(moved_eq D r).low]
    module
  rw [flipB_zero,flipB_one,(moved_eq D r).high]
  module

theorem moved_end4 (D : Basis Bool R V) (r : R) :
    Move (flipB (moved D r)) D ((1+r)-1) (2-(1+r)) (1+r) (1-(1+r)) := by
  constructor
  · rw [flipB_zero,(moved_eq D r).high]
    module
  rw [flipB_one,(moved_eq D r).low]
  module

theorem shear_det (r : R) : (1+r)*(1-r)-(-r)*r=1 := by ring

theorem swap_det (r : R) : (r-1)*(1-r)-(2-r)*r=-1 := by ring

theorem flags [IsDomain R] (r : R) (hc : write (moved D r) n a = write D n b)
    (ht : t ≠ 0) {z s : ℚ} (hs : 0<s) (hu : s<1) (H : ℤ) :
    (t ∣ r → (Allowed t H z s a ↔ Allowed t H z s b)) ∧
    (t ∣ 1-r → (Allowed t H z s a ↔ Allowed t H z s (b ∘ Fin.rev))) ∧
    (t ∣ 1+r → (Allowed t H z s (a ∘ Fin.rev) ↔ Allowed t H z s b)) := by
  refine ⟨fun h => (moved_eq D r).transfers hc ht h hs hu (d:=1) ?_ H,
    fun h => (moved_end2 D r).transfers (hc.trans (reversed D b).symm)
      ht h hs hu (d:=-1) ?_ H,
    fun h => (moved_end4 D r).transfers ((reversed _ a).trans hc)
      ht h hs hu (d:=-1) ?_ H⟩
  · rw [shear_det,one_mul]
  · rw [swap_det,neg_mul_neg,one_mul]
  rw [swap_det,neg_mul_neg,one_mul]
end

end
end EPI.FastChain
