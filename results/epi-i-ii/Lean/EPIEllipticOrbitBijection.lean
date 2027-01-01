import EPIEllipticOrbitLabels

/-! The index of a jet labels exactly one Fourier orbit. No separate lattice count or fixed-point count. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

def Labels (h N : ℤ) {l : ℕ → ℤ} (c : Index n l) (u : ℤ) (e : ℕ) : Prop :=
  Orbit n h (freq N l c.1 c.2) c.1.val u e

theorem label_unique (b : Balanced n h l) (x y : Index n l)
    (f : Labels h N x u e) (g : Labels h N y u e) : x = y := by
  obtain ⟨i,k⟩ := x
  obtain ⟨j,t⟩ := y
  obtain ⟨r,w⟩ := (label_props b N i k).unique (label_props b N j t) b
    (Orbit.trans f (Orbit.symm g))
  obtain rfl := Fin.ext w
  have q : t = k := by
    apply Fin.ext
    unfold freq at r
    split at r <;> omega
  rw [q]

theorem unique_column (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n)
    (a : Even (u+N-e)) : ∃! c : Index n l, Labels h N c u e := by
  obtain ⟨v,d,g,o⟩ := representative b p m a
  let i : Fin (n+1) := ⟨d,Nat.lt_succ_of_le g.bound⟩
  obtain ⟨k,r⟩ := label_onto (i:=i) g
  have q : Labels h N (⟨i,k⟩ : Index n l) u e := by
    change Orbit n h (freq N l i k) i.val u e
    rw [r]
    exact o
  exact ⟨⟨i,k⟩,q,fun y t => label_unique b y _ t q⟩

theorem labels_iff (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n) :
    Even (u+N-e) ↔ ∃! c : Index n l, Labels h N c u e := by
  refine ⟨unique_column b p m,?_⟩
  rintro ⟨c,f,_⟩
  exact Orbit.parity f p (label_props b N c.1 c.2).parity

end
end EPI.Elliptic
