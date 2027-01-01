import EPI.SeamRaise

/-! The jet quotient at a node embeds into the two branch jets. For any input there is at most one truncated auxiliary multiplier. -/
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

def Short (m : ℕ) (g : R K) : Prop := g = 0 ∨ g.totalDegree + 2 < m

structure Division (j : R K) (m : ℕ) (f g : R K) : Prop where
  short : Short m g
  remainder : f-j*g ∈ markedIdeal (0,0) ^ m

theorem Short.sub (l : Short m f) (t : Short m g) : Short m (f-g) := by
  rcases l with rfl|l
  · simpa [Short] using t
  rcases t with rfl|t
  · exact .inr (by rwa [sub_zero])
  exact .inr (by have := totalDegree_sub f g;omega)

theorem Nodal.divide_jet (h : Nodal x j) (l : Along m (atNode x f)) :
    ∃ g, Division j m f g := by
  induction m with
  | zero => exact ⟨0,.inl rfl,by simp⟩
  | succ m ih =>
    obtain ⟨u,r,v⟩ := ih (l.weaken (by omega))
    obtain ⟨w,s,y⟩ := h.step v (by rw [map_sub,map_mul,h.vanishes,zero_mul,sub_zero];exact l)
    refine ⟨u+w,?_,by rw [mul_add,← sub_sub];exact y⟩
    rcases r with rfl|r
    · rw [zero_add];exact s.imp_right Nat.lt_succ_of_le
    rcases s with rfl|s
    · exact .inr (by rw [add_zero];omega)
    exact .inr (by have := totalDegree_add u w;omega)

theorem Nodal.restrict (h : Nodal x j) (l : f-j*g ∈ markedIdeal (0,0) ^ m) :
    Along m (atNode x f) := by
  have t := along_of_mem h.chart l
  rwa [map_sub,map_mul,h.vanishes,zero_mul,sub_zero] at t

theorem Nodal.unique (h : Nodal x j) {u w : R K}
    (a : Division j m f u) (b : Division j m f w) : u = w := by
  have v : j*(u-w) ∈ markedIdeal (0,0) ^ m := by
    rw [show j*(u-w) = (f-j*w)-(f-j*u) by ring]
    exact Ideal.sub_mem _ b.remainder a.remainder
  have z := h.order.cancel v
  apply sub_eq_zero.mp
  rcases a.short.sub b.short with r|r
  · exact r
  by_contra t
  obtain ⟨i,q⟩ := support_nonempty.mpr t
  have y := minimum z (u:=i) (by rwa [unshift])
  have l : i.degree ≤ (u-w).totalDegree := le_totalDegree q
  omega

theorem Nodal.criterion (h : Nodal x j) :
    Along m (atNode x f) ↔ ∃! g, Division j m f g := by
  refine ⟨fun z => ?_,fun ⟨_,b,_⟩ => h.restrict b.remainder⟩
  obtain ⟨g,b⟩ := h.divide_jet z
  exact ⟨g,b,fun _ t => h.unique t b⟩

end
end EPI.Incidence.Coble.Seam
