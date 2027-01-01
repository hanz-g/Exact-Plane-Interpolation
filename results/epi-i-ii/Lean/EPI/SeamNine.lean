import EPI.SeamSpecialize

/-! The last nine points need not remain fixed. Any nearby marked sextic and the square of the cubic through its last nine nodes give independent sextics. -/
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

variable {G : Fin (m+1) → R K} {g' : Fin (m+1) → A}

variable {P₀ : K × K} {h : K}

open EPI.Incidence.Coble.Torsion
variable {L S : Type*} [Field L] [CommRing S] {π : Place S K L}
    {v' : Ten → L × L} {j' f' : R L} {P' : L × L} {h' : L}
    {W' G' : Fin (m+1) → R L}

open EPI.Incidence.Coble.Normal

theorem square_away (t : Actual v nine f) :
    f*f ∈ sections v twiceNine ∧ f*f ∉ markedIdeal (v 0) ^ 1 := by
  have b := t.mul t
  rw [nine_add] at b
  exact ⟨b.mem,(b.order 0).2⟩

theorem sextic_inside (u : j ∈ sections v J) :
    j ∈ sections v twiceNine ∧ j ∈ markedIdeal (v 0) ^ 1 := by
  obtain ⟨d,l⟩ := mem_sections.mp u
  refine ⟨mem_sections.mpr ⟨d,fun i => Ideal.pow_le_pow_right ?_ (l i)⟩,
    Ideal.pow_le_pow_right (by decide : 1 ≤ 2) (l 0)⟩
  by_cases a : i = 0 <;> simp [ordersOf,J,twiceNine,systemClass,a]

theorem two_moving (u : j ∈ sections v J) (a : j ≠ 0) (t : Actual v nine f) :
    1 < finrank K (sections v twiceNine) := by
  obtain ⟨b,z⟩ := square_away t
  obtain ⟨c,r⟩ := sextic_inside u
  by_contra! l
  have eq : Submodule.span K {j} = sections v twiceNine := by
    apply Submodule.eq_of_le_of_finrank_le (by rw [Submodule.span_singleton_le_iff_mem];exact c)
    rwa [finrank_span_singleton a]
  rw [← eq,Submodule.mem_span_singleton] at b
  obtain ⟨q,w⟩ := b
  apply z
  rw [← w,smul_eq_C_mul]
  exact Ideal.mul_mem_left _ _ r

theorem moving_slow [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
    (t : MarkedPair π (site (point e)) v') (u : j' ∈ sections v' J) (a : j' ≠ 0)
    (P : L × L) : Effective (Function.update v' 0 P) slow := by
  obtain ⟨_,q,_,_,h,_,_⟩ := t.equations nine_primitive
  apply Normal.impose
  have l : ∀ i, i ≠ 0 → (Function.update v' 0 P) i = v' i :=
    fun i b => Function.update_of_ne b _ _
  rw [le_antisymm (other_sites l) (other_sites fun i b => (l i b).symm)]
  exact two_moving u a h

end
end EPI.Incidence.Coble.Seam
