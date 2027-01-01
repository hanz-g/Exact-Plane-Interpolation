import EPI.TorsionObstruction

/-! Scalar pairs on an integral local base. Only a residue homomorphism and an injective generic homomorphism are needed, with no choice of uniformizer. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

structure Place (S K L : Type*) [CommRing S] [Field K] [Field L] where
  special : S →+* K
  generic : S →+* L
  onto : Function.Surjective special
  inj : Function.Injective generic
  unit : ∀ ⦃s : S⦄, special s ≠ 0 → IsUnit s

def Related (p : Place S K L) (a : K) (u : L) :=
  ∃ s, p.special s = a ∧ p.generic s = u

variable {p : Place S K L} {a b : K} {u v : L}

theorem lift_value (p : Place S K L) (a : K) : ∃ y, Related p a y := by
  obtain ⟨s,h⟩ := p.onto a
  exact ⟨_,s,h,rfl⟩

theorem Related.zero (p : Place S K L) : Related p 0 0 := ⟨0,map_zero _,map_zero _⟩
theorem Related.one (p : Place S K L) : Related p 1 1 := ⟨1,map_one _,map_one _⟩
theorem Related.nat (p : Place S K L) (n : ℕ) : Related p n n :=
  ⟨n,map_natCast _ _,map_natCast _ _⟩

theorem Related.unique (h : Related p a u) (g : Related p b u) : a = b := by
  obtain ⟨r,rfl,rfl⟩ := h
  obtain ⟨s,rfl,t⟩ := g
  exact congrArg _ (p.inj t.symm)

theorem Related.ne (h : Related p a u) (t : a ≠ 0) : u ≠ 0 :=
  fun e => t (h.unique (by rw [e];exact .zero _))

theorem Related.add (h : Related p a u) (g : Related p b v) : Related p (a+b) (u+v) := by
  obtain ⟨r,rfl,rfl⟩ := h
  obtain ⟨s,rfl,rfl⟩ := g
  exact ⟨r+s,map_add _ _ _,map_add _ _ _⟩

theorem Related.sub (h : Related p a u) (g : Related p b v) : Related p (a-b) (u-v) := by
  obtain ⟨r,rfl,rfl⟩ := h
  obtain ⟨s,rfl,rfl⟩ := g
  exact ⟨r-s,map_sub _ _ _,map_sub _ _ _⟩

theorem Related.mul (h : Related p a u) (g : Related p b v) : Related p (a*b) (u*v) := by
  obtain ⟨r,rfl,rfl⟩ := h
  obtain ⟨s,rfl,rfl⟩ := g
  exact ⟨r*s,map_mul _ _ _,map_mul _ _ _⟩

theorem Related.pow (h : Related p a u) (n : ℕ) : Related p (a^n) (u^n) := by
  obtain ⟨s,rfl,rfl⟩ := h
  exact ⟨s^n,map_pow _ _ _,map_pow _ _ _⟩

theorem Related.inv (h : Related p a u) (t : a ≠ 0) : Related p a⁻¹ u⁻¹ := by
  have m := h.ne t
  obtain ⟨s,rfl,rfl⟩ := h
  obtain ⟨r,y⟩ := (p.unit t).exists_right_inv
  exact ⟨r,(inv_eq_of_mul_eq_one_right (by rw [← map_mul,y,map_one])).symm,
    (inv_eq_of_mul_eq_one_right (by rw [← map_mul,y,map_one])).symm⟩

theorem Related.sum {ι : Type*} (s : Finset ι) {f : ι → K} {g : ι → L}
    (h : ∀ i ∈ s, Related p (f i) (g i)) : Related p (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact .zero _
  | @insert i s t ih =>
    rw [sum_insert t,sum_insert t]
    exact (h _ (mem_insert_self _ _)).add (ih (fun j k => h j (mem_insert_of_mem k)))

end
end EPI.Incidence.Coble.Torsion
