import EPI.FastContactsFrame

/-! A single binary form determines the eleven reduced points on every normal ruling. The formula also records which point is on the seam. -/
namespace EPI.Incidence.Coble.FastContacts
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

variable {W R₀ G₀ : Levels → Bin K} {y : Input → PowerSeries K}
variable {q : Bin (Geometric K)} {v : Ten → Geometric K × Geometric K}
variable {j : Ten} {k : Fin 4} {r : Fin 9}

open FastCurve
variable {b₀ b₁ : Bool} {Y : Fin 2 → Bin K}

variable {q₀ : Bin K} {r₀ s₀ : K} {k₀ k₁ : K} {j₀ j₁ : Fin 11}

variable {M : Frame K} {ν : Fin 2 → K}

structure Ruling (x : Point K) (ν : Fin 2 → K) (Q : Bin K) (M : Frame K) : Prop where
  axis_eq : M.s = eval ν (axis K)
  quad_eq : M.q = eval ν (conic K)
  formula : ∃ k l : K, k ≠ 0 ∧ l ≠ 0 ∧ ∀ a b,
    k * Bridge.atPair a b Q = l * Bridge.atPair (M.left a b) (M.right a b) (splitForm x)

theorem split_hits (o : Marked.Open x₀) (M : Frame K) (a b : K) :
    Bridge.atPair (M.left a b) (M.right a b) (splitForm x₀) = 0 ↔ ∃ j, Hit x₀ M a b j := by
  rw [splitForm,map_mul,pair_const,mul_eq_zero,or_iff_right (show x₀ 4 ≠ 0 from o.top),map_prod,
    Finset.prod_eq_zero_iff]
  simp only [mem_univ,true_and,map_sub,map_mul,pair_const,pair_left,pair_right,sub_eq_zero,Hit]

theorem Ruling.roots (t : Ruling x₀ ν q₀ M) (o : Marked.Open x₀)
    (d : EPI.Incidence.value Marked.system x₀ = 0) (n : a ≠ 0 ∨ b ≠ 0) :
    Bridge.atPair a b q₀ = 0 ↔ ∃! j, Hit x₀ M a b j := by
  obtain ⟨k,l,r,s,h⟩ := t.formula
  have z : Bridge.atPair a b q₀ = 0 ↔ ∃ j, Hit x₀ M a b j := by
    rw [← split_hits o,← mul_eq_zero_iff_left r,h,mul_eq_zero_iff_left s]
  refine ⟨fun v => ?_,fun w => z.mpr w.exists⟩
  obtain ⟨j,p⟩ := z.mp v
  exact ⟨j,p,fun _ q => hit_unique o d n q p⟩

theorem Ruling.seam (t : Ruling x₀ ν q₀ M) (j : Fin 11) :
    Hit x₀ M 1 0 j ↔ eval ν (conic K) = parameters x₀ j * eval ν (axis K) := by
  simp [Hit,Frame.left,Frame.right,t.axis_eq,t.quad_eq]

theorem Ruling.simple [CharZero K] (t : Ruling (point e) ν q₀ M) : SimpleFinite q₀ := by
  obtain ⟨_,_,_,s,h⟩ := t.formula
  exact simple_test e M.invertible s h

end
end EPI.Incidence.Coble.FastContacts
