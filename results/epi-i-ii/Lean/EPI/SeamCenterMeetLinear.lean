import EPI.SeamCenterMeetNormalize

/-! The affine cut and projective homogenization preserve the first-order error, before taking the special fiber. -/
namespace EPI.Incidence.Coble.CenterMeet
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.Overlap EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.Torsion
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {P Q F G : Bin A} {j h a b d u v : A}
variable {σ : A →+* B} {τ : B →+* R} {x y : B}

open Image
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {ρ : Plane K →+* A} {k t : A} {S T : Expansion K m}

variable {i j l : Patch} {d : ℕ}

variable {z : Fin 2 → K} {a₀ b₀ : K} {g : Plane K}
variable {D : Expansion K 11} {E : Expansion K 1}

variable {D' : Expansion K 11} {E' : Expansion K 1}
variable {R₀ U : Levels → Bin K} {U' : Levels → Bin (Geometric K)}
variable {j' r' : Bin (Geometric K)}

variable {f g₀ : Bin K} {p : K × K} {r i₀ : Fin 2}

theorem cut_sum (q : Bin K) (i : Fin 2) (m : ℕ) (S : Finset (Fin 2 →₀ ℕ))
    (h : q.support ⊆ S) :
    cut i m q = ∑ d ∈ S, C (q.coeff d) * X 0 ^ (d.degree-m) * X 1 ^ d i.rev := by
  refine sum_subset h ?_
  intro d _ b
  rw [notMem_support_iff.mp b,map_zero,zero_mul,zero_mul]

theorem cut_step (f g : Bin K) (a : K) (i : Fin 2) (m : ℕ) :
    cut i m (f + g*C a) = cut i m f + cut i m g * C a := by
  let S := f.support ∪ g.support ∪ (f+g*C a).support
  have h : f.support ⊆ S := (subset_union_left.trans subset_union_left)
  have k : g.support ⊆ S := (subset_union_right.trans subset_union_left)
  have l : (f+g*C a).support ⊆ S := subset_union_right
  rw [cut_sum _ i m _ l,cut_sum _ i m _ h,cut_sum _ i m _ k,sum_mul,← sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [mul_comm g (C a),AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_C_mul,map_add,map_mul]
  ring

theorem strict_step (f g : Bin K) (a : K) (p : K × K) (i : Fin 2) (m : ℕ) :
    strict p i m (f + g*C a) = strict p i m f + strict p i m g * C a := by
  rw [PlaneBlowup.strict,map_add,map_mul,atPoint_C,cut_step]
  rfl

theorem strict_empty (p : K × K) (i : Fin 2) (m : ℕ) :
    strict p i m (0 : Bin K) = 0 := by simp [PlaneBlowup.strict,PlaneBlowup.cut]

theorem form_step (f g : Bin K) (a : K) (d : ℕ) :
    ValuedArc.form d (f + g*C a) = ValuedArc.form d f + ValuedArc.form d g * C a := by
  simp only [ValuedArc.form,pack,mul_comm g (C a),AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_C_mul,map_add,map_mul,sum_mul,← sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem form_empty (K : Type*) [Field K] (d : ℕ) :
    ValuedArc.form d (0 : Bin K) = 0 := by simp [ValuedArc.form,pack]

end
end EPI.Incidence.Coble.CenterMeet
