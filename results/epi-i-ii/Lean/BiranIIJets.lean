import BiranIITaylor

/-! A single affine jet equation and its exact directional interpretation.
    The directional test is an equivalence over every infinite field. -/
namespace BiranII
open Module Polynomial LinearMap
noncomputable section
variable {K : Type*} [Field K] {k : ℕ} {ι : Type*}

def vanishes (n : ℕ) (p : K × K) (f : K × K → K) : Prop :=
  ∀ w : K × K, ∃ l : K[X], (∀ t, l.eval t = f (p + t • w)) ∧ X^n ∣ l

def layerJet (p : K × K) (n k : ℕ) : Layer K k →ₗ[K] Lower K n :=
  LinearMap.pi (fun j => hasseLayer p k j.val)

def truncatedJet (p : K × K) (n d : ℕ) : Lower K d →ₗ[K] Lower K n :=
  ∑ i : Fin d, (layerJet p n i.val).comp (proj i)

def planeValue (c : Lower K k) (p : K × K) : K := ∑ i, homValue (c i) p

def planeLine (p w : K × K) (c : Lower K k) : K[X] :=
  ∑ i, restrictLine p w (c i)

theorem planeLine_eval (p w : K × K) (c : Lower K k) (t : K) :
    (planeLine p w c).eval t = planeValue c (p + t • w) := by
  simp only [planeLine,eval_finsetSum,restrictLine_eval,planeValue]

theorem planeLine_coeff (p w : K × K) (c : Lower K k) (n : ℕ) (j : Fin n) :
    (planeLine p w c).coeff j.val = homValue (truncatedJet p n k c j) w := by
  rw [planeLine,finsetSum_coeff,truncatedJet,LinearMap.sum_apply,Finset.sum_apply]
  change _ = valueMap K j.val w _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact hasseLayer_line p w (c i) j.val

theorem jet_zero_iff [Infinite K] (n : ℕ) (p : K × K) (c : Lower K k) :
    truncatedJet p n k c = 0 ↔ vanishes n p (planeValue c) := by
  constructor
  · intro h w
    refine ⟨planeLine p w c, planeLine_eval p w c, X_pow_dvd_iff.mpr ?_⟩
    intro i hi
    let j : Fin n := ⟨i,hi⟩
    change (planeLine p w c).coeff j.val = 0
    rw [planeLine_coeff p w c n j,h]
    exact (valueMap K i w).map_zero
  · intro h
    funext j
    apply (hom_zero_iff _).mpr
    intro w
    obtain ⟨l,he,hd⟩ := h w
    have e : planeLine p w c = l :=
      Polynomial.funext fun t => (planeLine_eval p w c t).trans (he t).symm
    rw [← planeLine_coeff p w c n j,e]
    exact X_pow_dvd_iff.mp hd _ j.isLt

end
end BiranII
