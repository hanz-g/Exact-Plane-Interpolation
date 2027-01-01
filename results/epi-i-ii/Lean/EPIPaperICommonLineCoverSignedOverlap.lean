import EPIPaperICommonFibreNormalizationMap

/-! I, §7.4. The overlap computation on the two affine lines with exponents of either sign. Only one injective restriction is needed and the overlap ring need not be a domain. -/

namespace EPI.FastChain.LineCover
noncomputable section
set_option autoImplicit false
open Polynomial Module
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (chart_reflect)
universe u
variable {K R : Type u} [Field K] [CommRing R] {f g : K[X]} {d : ℤ} {m : ℕ}
    {φ ψ : K[X] →+* R}

section
/-! Compute on the ordinary overlap using just the polynomial coordinate and its inverse. Only the first restriction must be known injective. -/
structure Reciprocal (φ ψ : K[X] →+* R) : Prop where
  inj : Function.Injective φ
  constants : ψ.comp C = φ.comp C
  inverse : φ X * ψ X = 1

theorem Reciprocal.reflect (a : Reciprocal φ ψ) (hf : f.natDegree ≤ m) :
    ψ (Polynomial.reflect m f) * φ X ^ m = φ f := by
  let v : Invertible (φ X) := ⟨ψ X,(mul_comm _ _).trans a.inverse,a.inverse⟩
  exact chart_reflect φ ψ a.constants rfl hf

theorem Reciprocal.swap_power (a : Reciprocal φ ψ) (hg : g.natDegree ≤ m) :
    ψ g * φ X ^ m = φ (Polynomial.reflect m g) := by
  have h : (Polynomial.reflect m g).natDegree ≤ m :=
    natDegree_reflect_le.trans (max_le le_rfl hg)
  simpa only [reflect_reflect] using a.reflect h

theorem Reciprocal.other (a : Reciprocal φ ψ) : Function.Injective ψ := by
  intro p q e
  let k := max p.natDegree q.natDegree
  have z : φ (Polynomial.reflect k p) = φ (Polynomial.reflect k q) := by
    rw [← a.swap_power (le_max_left ..),← a.swap_power (le_max_right ..),e]
  simpa only [reflect_reflect] using congrArg (Polynomial.reflect k) (a.inj z)

theorem Reciprocal.symm (a : Reciprocal φ ψ) : Reciprocal ψ φ :=
  ⟨a.other,a.constants.symm,(mul_comm _ _).trans a.inverse⟩
end

section
/-! Clear the second chart by exactly the degree of its coefficient, with the line degree still a signed integer. -/
def Match (φ ψ : K[X] →+* R) (d : ℤ) (f g : K[X]) : Prop :=
  φ f * (φ X)^(-d).toNat = ψ g * (φ X)^d.toNat

theorem Match.cleared (a : Reciprocal φ ψ) (h : Match φ ψ d f g) :
    f * X^((-d).toNat + g.natDegree) = (reflect g.natDegree g) * X^d.toNat := by
  apply a.inj
  rw [map_mul,map_pow,pow_add,← mul_assoc,h,map_mul,map_pow,← a.swap_power le_rfl]
  exact mul_right_comm _ _ _

theorem Match.degree (a : Reciprocal φ ψ) (h : Match φ ψ d f g) (hf : f ≠ 0) :
    (f.natDegree:ℤ) ≤ d := by
  have e := congrArg natDegree (h.cleared a)
  rw [natDegree_mul_X_pow _ hf] at e
  have v := natDegree_mul_le (p:=reflect g.natDegree g) (q:=X^d.toNat)
  have u : (reflect g.natDegree g).natDegree ≤ g.natDegree :=
    natDegree_reflect_le.trans (max_le le_rfl le_rfl)
  rw [natDegree_X_pow] at v
  omega

theorem Match.degreeLT (a : Reciprocal φ ψ) (h : Match φ ψ d f g) :
    f ∈ Polynomial.degreeLT K (d+1).toNat := by
  by_cases hf : f = 0
  · exact hf ▸ Submodule.zero_mem _
  have v := h.degree a hf
  rw [mem_degreeLT,degree_eq_natDegree hf]
  exact WithBot.coe_lt_coe.mpr (show f.natDegree < (d+1).toNat by omega)
end

section
/-! A coefficient on the first affine has a unique partner exactly at the expected degree cut, even for negative twists. -/
theorem Reciprocal.unit (a : Reciprocal φ ψ) : IsUnit (φ X) :=
  ⟨⟨φ X,ψ X,a.inverse,(mul_comm _ _).trans a.inverse⟩,rfl⟩

theorem Match.unique (a : Reciprocal φ ψ) {g' : K[X]} (h : Match φ ψ d f g)
    (h' : Match φ ψ d f g') : g = g' :=
  a.other ((a.unit.pow d.toNat).mul_right_cancel (Eq.trans (Eq.symm h) h'))

theorem Reciprocal.partner (a : Reciprocal φ ψ) (h : f ∈ degreeLT K (d+1).toNat) :
    Match φ ψ d f (Polynomial.reflect d.toNat f) := by
  unfold Match
  by_cases hf : f = 0
  · rw [hf,reflect_zero,map_zero,map_zero,zero_mul,zero_mul]
  rw [mem_degreeLT,degree_eq_natDegree hf] at h
  have hc : f.natDegree < (d+1).toNat := WithBot.coe_lt_coe.mp h
  rw [a.reflect (show f.natDegree ≤ d.toNat by omega),
    show (-d).toNat = 0 by omega,pow_zero,mul_one]

theorem match_iff (a : Reciprocal φ ψ) :
    Match φ ψ d f g ↔ f ∈ degreeLT K (d+1).toNat ∧ g = reflect d.toNat f :=
  ⟨fun h => ⟨h.degreeLT a,h.unique a (a.partner (h.degreeLT a))⟩,
    by rintro ⟨u,rfl⟩;exact a.partner u⟩
end

end
end EPI.FastChain.LineCover
