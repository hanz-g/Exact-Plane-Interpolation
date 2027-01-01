import EPI.SeamReadback

/-! Variations of the plane representatives in a fixed marked configuration. Those meeting the simple-point test have zero obstruction. -/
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

variable {w r g₀ g₁ : Levels → R K}

variable {w' r' : Levels → R K} {z z' : Fin 11 → K}

def fixedRows (j f : R K) (w g : Levels → R K) (i : Levels) :=
  translated f w i - j*g i

structure Free (x : Point K) (w : Levels → R K) : Prop where
  start : ∃ c : K, w 0 = C c
  layer_mem : ∀ i, w i ∈ sections (site x) (layer i.val 0)

theorem fixed_simple (t : f ∈ markedIdeal (0,0) ^ 1) (z : j ∈ markedIdeal (0,0) ^ 2)
    (h : ∀ i, fixedRows j f w g₀ i ∈ markedIdeal (0,0) ^ 1) (i) :
    w i ∈ markedIdeal (0,0) ^ 1 := by
  have b := h i
  have a := mem_one.mp (Ideal.pow_le_pow_right (by decide : 1 ≤ 2) z)
  rw [mem_one,fixedRows,map_sub,map_mul,a,zero_mul,sub_zero] at b
  have y := congrFun (translated_map (eval (markCoordinate ((0,0) : K × K))) f w) i
  rw [mem_one.mp t,translated_zero,Function.comp_apply,Function.comp_apply] at y
  exact mem_one.mpr (y.symm.trans b)

theorem Free.simple_zero (l : Free x w) (b : w 0 ∈ markedIdeal (0,0) ^ 1) : w 0 = 0 := by
  obtain ⟨a,t⟩ := l.start
  rw [t,mem_one,eval_C] at b
  rw [t,b,map_zero]

theorem Free.traces (l : Free (point e) w) (b : ∀ i, w i ∈ markedIdeal (0,0) ^ 1) :
    ∃ r : Levels → R K, r 0 = 0 ∧ (∀ i, (r i).IsHomogeneous 22) ∧
      ∀ i, Planar (point e) i.val (w i) (r i) := by
  have a (i) : ∃ p : R K, (i = (0:Levels) → p = 0) ∧ p.IsHomogeneous 22 ∧
      Planar (point e) i.val (w i) p := by
    by_cases t : i = 0
    · subst i
      refine ⟨0,fun _ => rfl,isHomogeneous_zero ..,add_point (l.layer_mem 0) (b 0),
        0,isHomogeneous_zero ..,?_,by simp⟩
      rw [l.simple_zero (b 0),map_zero]
    obtain ⟨n,k⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using t : i.val ≠ 0)
    have u := add_point (l.layer_mem i) (b i)
    rw [k] at u ⊢
    obtain ⟨p,r,d⟩ := represent e n u
    exact ⟨p,fun v => (t v).elim,d,r⟩
  choose r c h s using a
  exact ⟨r,c 0 rfl,h,s⟩

theorem Free.trivial (l : Free (point e) w) (a : Nodal (point e) j)
    (u : Aligned (point e) f) (h : ∀ i, fixedRows j f w g₀ i ∈ markedIdeal (0,0) ^ 1) :
    Response (point e) f (fixedRows j f w g₀) 0 := by
  obtain ⟨r,z,b,t⟩ := l.traces (fixed_simple u.order a.order.1 h)
  refine ⟨r,⟨b,h,fun i => ?_⟩,?_⟩
  · rw [profile_planar t,Function.comp_apply,fixedRows,map_sub,map_mul,a.vanishes,
      zero_mul,sub_zero,sub_self]
    exact Along.zero _
  rw [Bridge.difference_zero]
  change Bridge.paired (point e) (r 0)
  simp [z,Bridge.paired,Bridge.normalized]

end
end EPI.Incidence.Coble.Seam
