import EPI.ImplicitStep

/-! All successive corrections can be chosen while preserving an arbitrary initial jet. No uniqueness condition on the possible corrections is required. -/
namespace EPI.Incidence.Implicit
noncomputable section
set_option autoImplicit false

variable {ι κ : Type*} {K : Type*} [Field K] {A B : Type*} [CommRing A] [CommRing B]
variable {n : ℕ} {u v : ι → K}

variable {F : κ → Expression ι}

open PowerSeries
variable {x y : ι → PowerSeries K} {w : κ → PowerSeries K}

variable {r : ℕ}

def Stage (F : κ → Expression ι) (u : ι → K) (w : κ → PowerSeries K)
    (x : ι → PowerSeries K) (r n : ℕ) :=
  {y // Approx F u w (r+n) y ∧ Van (X^r) (y-x)}

theorem advance (t : Function.Surjective (differential F u)) (l : 0 < r)
    (y : Stage F u w x r n) :
    ∃ z : Stage F u w x r (n+1), Van (X^(r+n)) (z.val-y.val) := by
  obtain ⟨z,a,_,h⟩ := improve t (by omega) y.property.1
  refine ⟨⟨z,?_,Van.chain (h.weaken (pow_dvd_pow _ (by omega))) y.property.2⟩,h⟩
  rwa [← add_assoc]

def tower (t : Function.Surjective (differential F u)) (l : 0 < r)
    (s : Approx F u w r x) : (n : ℕ) → Stage F u w x r n
  | 0 => ⟨x,s,by intro i;simp⟩
  | n+1 => Classical.choose (advance t l (tower t l s n))

theorem increments (t : Function.Surjective (differential F u)) (l : 0 < r)
    (s : Approx F u w r x) (n : ℕ) :
    Van (X^n) ((tower t l s (n+1)).val - (tower t l s n).val) := by
  rw [tower]
  exact (Classical.choose_spec (advance t l (tower t l s n))).weaken (pow_dvd_pow _ (by omega))

theorem lift (t : Function.Surjective (differential F u)) (l : 0 < r)
    (s : Approx F u w r x) :
    ∃ y, run F X y = w ∧ Van (X^r) (y-x) ∧ constantCoeff ∘ y = u := by
  obtain ⟨y,q⟩ := (series_complete K).pointwise
    (u:=fun n => (tower t l s n).val) (increments t l s)
  have d := (q r).chain (tower t l s r).property.2
  refine ⟨y,?_,d,((residue K).same (d.weaken (dvd_pow_self _ l.ne'))).trans s.1⟩
  apply sub_eq_zero.mp
  funext i
  apply (series_complete K).sep
  intro n
  have g := continuous (by omega : 0 < n+1) (q (n+1)) F
  have v := (tower t l s (n+1)).property.1.2
  exact ((g.weaken (pow_dvd_pow _ (by omega : n ≤ n+1))).chain
    (v.weaken (pow_dvd_pow _ (by omega)))) i

end
end EPI.Incidence.Implicit
