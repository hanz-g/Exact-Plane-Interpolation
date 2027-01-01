import EPI.SeamSimple

/-! Reconstruct a degree-22 trace in every layer from the central equations. The constant of the leading line need not be imposed in advance. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


open Bridge BiranII
variable {A : Type*} [CommRing A] {P : Bin A} {B C' : Bin (Bin K)}

variable {x : Point K} {p q : Bin K} {F : H 3 K}

open EPI.Leading

variable {a b : Rat K}

variable {T : Type*} [CommRing T] {u w : Fin (m+1) → A} {c : A}

variable {W R' : Fin (m+1) → R K}

theorem represent (e : FieldOfDefinition →+* K) (n : ℕ)
    (t : f ∈ sections (site (point e)) (layer (n+1) 1)) :
    ∃ p, Planar (point e) (n+1) f p ∧ p.IsHomogeneous 22 := by
  obtain ⟨B,b⟩ := links e n
  let w : sections (site (point e)) (layer (n+1) 1) := ⟨f,t⟩
  obtain ⟨F,h,q,r⟩ := b w
  refine ⟨_,⟨t,F,h,q,?_⟩,(B w).property⟩
  rw [r,pow_one,← pow_mul,show 2*(n+1)-1=2*n+1 by omega,
    show 2*(n+1)=2*n+1+1 by omega,pow_succ _ (2*n+1)]
  ring

structure Stack (x : Point K) (W : Fin (m+1) → R K) : Prop where
  line : ∃ c : K, W 0 = X 0 + C c
  space : ∀ i, W i ∈ sections (site x) (layer i.val 0)

theorem relax (h : f ∈ sections v (layer n 1)) : f ∈ sections v (layer n 0) := by
  refine mem_sections.mpr ⟨(mem_sections.mp h).1,fun i => Ideal.pow_le_pow_right ?_ ((mem_sections.mp h).2 i)⟩
  by_cases t : i = 0 <;> simp [layer,systemClass,ordersOf,t]

theorem Seed.stack {w r : Levels → R K} (s : Seed x w r) : Stack x w :=
  ⟨⟨0,by rw [s.base,map_zero,add_zero]⟩,fun i => relax (s.plane i).1⟩

theorem Stack.base {G : Fin (m+1) → R K} (s : Stack x W)
    (h : Nodal x j) (u : Aligned x f) (t : Jets j f W G) : W 0 = X 0 := by
  obtain ⟨c,l⟩ := s.line
  rw [l,t.constant h.order.1 u.order l,map_zero,add_zero]

theorem Stack.traces {G : Fin (m+1) → R K} (s : Stack (point e) W)
    (h : Nodal (point e) j) (u : Aligned (point e) f) (t : Jets j f W G) :
    ∃ R' : Fin (m+1) → R K, (∀ i, Planar (point e) i.val (W i) (R' i)) ∧ ∀ i, (R' i).IsHomogeneous 22 := by
  have b (i : Fin (m+1)) : ∃ p, Planar (point e) i.val (W i) p ∧ p.IsHomogeneous 22 := by
    by_cases k : i = 0
    · subst i
      rw [s.base h u t]
      exact ⟨_,first _,old_hom _ _ _⟩
    have a := add_point (s.space i) (t.simple h.order.1 u.order i)
    obtain ⟨n,v⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using k : i.val ≠ 0)
    rw [v] at a ⊢
    exact represent e n a
  choose r t y using b
  exact ⟨r,t,y⟩

end
end EPI.Incidence.Coble.Seam
