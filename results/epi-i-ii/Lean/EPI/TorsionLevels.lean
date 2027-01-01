import EPI.TorsionJets

/-! Restriction spaces in the degree filtration, their product and power operations, and the boundedness of the two-term test. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
open Image EPIOneMarkedRees EPI.PolynomialJet MvPolynomial EPI.Leading
variable {K : Type*} [Field K] {f g r t : R K} {m n d : ℕ}
    {a b : Div} {v : Ten → K × K} {w : Fin 2 → K}

open EPIShared.ActualAtSitesMatrix

def twist (b : Div) (n : ℕ) : Div := (b.1+n,b.2)
abbrev layer (v : Ten → K × K) (f : R K) (b : Div) (n : ℕ) := W v f (twist b n)

@[simp] theorem twist_zero (b : Div) : twist b 0 = b := by simp [twist]

theorem twist_add (a b : Div) (m n : ℕ) :
    twist (a+b) (m+n) = twist a m + twist b n := by
  ext <;> simp [twist]
  ring

theorem twist_mult (a : Div) (m n : ℕ) :
    twist (m • a) (m*n) = m • twist a n := by
  ext <;> simp [twist,mul_add]

theorem twist_degree (b : Div) (n : ℕ) (l : 0 ≤ b.1) : 0 ≤ (twist b n).1 :=
  add_nonneg l (Int.natCast_nonneg n)

theorem layer_mono (v : Ten → K × K) (f : R K) (b : Div) : Monotone (layer v f b) := by
  intro m n e x t
  obtain ⟨p,a,rfl⟩ := mem_W.mp t
  obtain ⟨h,o⟩ := mem_sections.mp a
  refine mem_W.mpr ⟨p,mem_sections.mpr ⟨?_,o⟩,rfl⟩
  simp only [twist] at h ⊢
  omega

theorem layer_mul {x y : Coord f} (p : 0 ≤ a.1) (q : 0 ≤ b.1)
    (s : x ∈ layer v f a m) (t : y ∈ layer v f b n) :
    x*y ∈ layer v f (a+b) (m+n) := by
  rw [layer,twist_add]
  exact restriction_mul (twist_degree _ _ p) (twist_degree _ _ q) s t

theorem layer_one (v : Ten → K × K) (f : R K) : (1:Coord f) ∈ layer v f 0 0 := by
  rw [layer,twist_zero]
  exact mem_W.mpr ⟨1,(actual_unit v isUnit_one).mem,map_one _⟩

theorem layer_power {x : Coord f} (p : 0 ≤ a.1) (s : x ∈ layer v f a m) (k : ℕ) :
    x^k ∈ layer v f (k • a) (k*m) := by
  induction k with
  | zero => rw [pow_zero,zero_smul,zero_mul]; exact layer_one v f
  | succ k ih =>
    rw [pow_succ,succ_nsmul,Nat.succ_mul]
    exact layer_mul (by rw [Prod.smul_fst,nsmul_eq_mul];positivity) p ih s

theorem linear_layer (v : Ten → K × K) (f : R K) (w : Fin 2 → K) :
    res f (vanishAt w) ∈ layer v f 0 1 := by
  refine mem_W.mpr ⟨_,mem_sections.mpr ⟨linear_degree w,fun i => ?_⟩,rfl⟩
  simp [twist,ordersOf]

theorem linear_up (p : 0 ≤ a.1) {x : Coord f} (s : x ∈ layer v f a n) :
    res f (vanishAt w)*x ∈ layer v f a (n+1) := by
  simpa only [zero_add,add_comm 1] using layer_mul le_rfl p (linear_layer v f w) s

theorem linear_bounded (p : 0 ≤ a.1) (w : Fin 2 → K) (v : Ten → K × K)
    (f : R K) (d : ℕ) : Bounded (layer v f a) (res f (vanishAt w)) d := by
  intro y e
  obtain ⟨r,i,s,j,rfl⟩ := mem_image.mp e
  have c := layer_power le_rfl (linear_layer v f w) d
  rw [smul_zero,mul_one] at c
  have z := layer_mul le_rfl p c i
  rw [zero_add] at z
  exact (layer v f a _).sub_mem z (layer_mono v f a (Nat.le_add_right d d) j)

end
end EPI.Incidence.Coble.Torsion
