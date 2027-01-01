import EPI.BridgeChange

/-! A form with coefficients in K[X,Y] is determined by its values at scalar pairs. A form of the precise bidegree divisible by a fixed form of the same degree descends to K. -/
namespace EPI.Incidence.Coble.Bridge
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees Image MvPolynomial
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {m n : ℕ}

variable {s q P : Bin K} {F G : Bin (Bin K)}

theorem scalar_ext [Infinite K]
    (k : ∀ a b : K, atPair (C a) (C b) F = atPair (C a) (C b) G) : F = G := by
  apply MvPolynomial.funext_set (fun _ => Set.range (C : K →+* Bin K))
    (fun _ => Set.infinite_range_of_injective (C_injective _ _))
  intro x h
  obtain ⟨a,u⟩ := h 0 (Set.mem_univ _)
  obtain ⟨b,v⟩ := h 1 (Set.mem_univ _)
  have y : ![C a,C b] = x := by funext i;fin_cases i;exact u;exact v
  simpa only [atPair,y] using k a b

theorem scalar_value (u v : K) (h : q.IsHomogeneous n) (t : q ≠ 0)
    (l : s.IsHomogeneous n) (d : q ∣ s) (y : atPair u v q = 1) :
    s = q * C (atPair u v s) := by
  obtain ⟨b,rfl⟩ := d
  have i := homogeneous_quotient (n:=0) h t l
  have z := homogeneousComponent_eq_self i
  rw [homogeneousComponent_zero] at z
  rw [map_mul,y,one_mul]
  conv_rhs => rw [← z,pair_const]
  rw [z]

theorem descend [Infinite K] (u v : K) (h : q.IsHomogeneous n) (t : q ≠ 0)
    (y : atPair u v q = 1) (l : ∀ a b : K, (atPair (C a) (C b) F).IsHomogeneous n)
    (d : ∀ a b : K, q ∣ atPair (C a) (C b) F) :
    F = C q * MvPolynomial.map C (MvPolynomial.map (atPair u v) F) := by
  apply scalar_ext
  intro a b
  have k := scalar_value u v h t (l a b) (d a b) y
  rw [map_pair (atPair u v) _ _ F,pair_const,pair_const,map_pair C a b] at k
  rw [map_mul,pair_const]
  exact k

end
end EPI.Incidence.Coble.Bridge
