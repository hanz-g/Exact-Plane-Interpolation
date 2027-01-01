import EPIPaperICommonCoarsePivotPolynomials
import EPIPaperICommonFibreNormalizationMap

/-! I, §7.5. Signed products, the marked third jet and the determinant numerator on arbitrary ordinary opens. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
universe u
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
variable {R S V W : Type u} [CommRing R] [CommRing S] {d : ℕ}

section
/-! I, §7.5. The same expressions with signed powers are valid on every open avoiding the four ends. -/
open Polynomial
variable {K : Type u} [Field K] {z : Fin 3 → K} {u v : Fin 3 → ℤ} {N l : ℕ}

/-- Evaluation on an arbitrary open of the complement of the ends.
The marked section need not have been removed. -/
structure Away (z : Fin 3 → K) (R : Type u) [CommRing R] where
  φ : K[X] →+* R
  unit : ∀ i, IsUnit (φ (X-C (z i)))

namespace Away
variable (c : Away z R) (g : R →+* S)

def map : Away z S := ⟨g.comp c.φ,fun i => (c.unit i).map g⟩
def prod (a : Fin 3 → ℤ) : Rˣ := ∏ i, (c.unit i).unit ^ a i

theorem ext {c d : Away z R} (h : ∀ p, c.φ p = d.φ p) : c = d := by
  obtain ⟨c,u⟩ := c
  obtain ⟨d,v⟩ := d
  have e : c = d := RingHom.ext h
  subst d
  rfl

theorem map_prod (a : Fin 3 → ℤ) :
    Units.map (g : R →* S) (c.prod a) = (c.map g).prod a := by
  rw [prod,_root_.map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_zpow]
  congr 1
  apply Units.ext
  simp [map]

theorem eval_prod (a : Fin 3 → ℤ) : g (c.prod a) = ((c.map g).prod a : S) :=
  congrArg Units.val (c.map_prod g a)

theorem inv_prod (a : Fin 3 → ℤ) : g (↑(c.prod a)⁻¹ : R) = (↑((c.map g).prod a)⁻¹ : S) := by
  rw [← c.map_prod,← map_inv]
  rfl
end Away
end

section
/-! I, §7.5. The marked third jet survives evaluation on any ordinary open and all signed exponents. -/
open Polynomial
variable {K : Type u} [Field K] {z : Fin 3 → K} {u v : Fin 3 → ℤ} {N l : ℕ}
variable (c : Away z R)

theorem Away.val_prod (a : Fin 3 → ℤ) :
    (c.prod a : R) = ∏ i, (↑((c.unit i).unit ^ a i) : R) :=
  _root_.map_prod (Units.coeHom R) (fun i => (c.unit i).unit ^ a i) Finset.univ

theorem Away.part_unit (a : Fin 3 → ℤ) : IsUnit (c.φ (positivePart z a)) := by
  rw [positivePart,_root_.map_prod]
  exact IsUnit.prod_univ_iff.mpr (fun i => by rw [map_pow];exact (c.unit i).pow _)

theorem Away.clear_parts (u v : Fin 3 → ℤ) :
    c.φ (positivePart z (u-v)) * c.prod v = c.φ (positivePart z (v-u)) * c.prod u := by
  simp only [positivePart,_root_.map_prod,Pi.sub_apply,map_pow,c.val_prod,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have h (q : Rˣ) (x y : ℤ) :
      (q:R)^(x-y).toNat * ↑(q^y) = (q:R)^(y-x).toNat * ↑(q^x) := by
    have e : q^(x-y).toNat * q^y = q^(y-x).toNat * q^x := by
      rw [← zpow_natCast,← zpow_natCast,← zpow_add,← zpow_add]
      congr 1
      omega
    simpa using congrArg Units.val e
  simpa only [IsUnit.unit_spec] using h (c.unit i).unit (u i) (v i)

theorem MarkedEntry.third {p : K[X]} (h : MarkedEntry z u v N p) :
    c.φ X ^ 3 ∣ ↑(c.prod u) + ↑(c.prod v) * c.φ p := by
  apply (c.part_unit (v-u)).dvd_mul_left.mp
  have q := map_dvd c.φ h.jet
  rw [map_pow,map_add,map_mul] at q
  rw [mul_add,← c.clear_parts,show c.φ (positivePart z (v-u)) * (↑(c.prod v) * c.φ p) =
       c.φ (positivePart z (v-u)) * c.φ p * (c.prod v:R) by ac_rfl,← add_mul]
  exact dvd_mul_of_dvd_left q _
end

section
/-! I, §7.5. Evaluation at the reciprocal parameter commutes with every restriction. -/
open Polynomial
variable {K : Type u} [Field K] {z : Fin 3 → K} {u v : Fin 3 → ℤ} {N l : ℕ}
variable (c : Away z R) (h : IsUnit (c.φ X))

namespace Away

def rev : K[X] →+* R := eval₂RingHom (c.φ.comp C) (↑h.unit⁻¹ : R)

theorem rev_X : c.rev h X = (↑h.unit⁻¹ : R) := by simp [rev]
theorem rev_C : (c.rev h).comp C = c.φ.comp C := by
  ext a
  simp [rev]

theorem rev_map (g : R →+* S) :
    g.comp (c.rev h) = (c.map g).rev (h.map g) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [rev,map]
  simp only [RingHom.comp_apply,rev_X]
  exact (h.unit_inv_map g).symm.trans ((c.map g).rev_X (h.map g)).symm

theorem reflected {f : K[X]} (d : f.natDegree ≤ N) :
    c.φ f * (c.rev h X)^N = c.rev h (reflect N f) := by
  let _ := h.invertible
  have q : c.rev h X = ⅟(c.φ X) := by
    rw [c.rev_X]
    exact (invOf_eq_right_inv (show c.φ X * ↑h.unit⁻¹ = 1 from h.unit.mul_inv)).symm
  rw [← chart_reflect c.φ (c.rev h) (c.rev_C h) q d,mul_assoc,
    ← mul_pow,q,mul_invOf_self,one_pow,mul_one]
end Away
end

section
/-! I, §7.5. The first column tracks the third jet, and the second yields the required cancellation off the mark. -/
open Polynomial
variable {K : Type u} [Field K] {z : Fin 3 → K} {u v : Fin 3 → ℤ} {N l : ℕ}
variable (c : Away z R) (h : IsUnit (c.φ X))
variable (p : PivotPolys z u v N l)

namespace PivotPolys

def lower := (c.prod v:R) * c.φ p.entry
def upper := (↑(c.prod v)⁻¹:R) * ((c.rev h X)^N * c.rev h p.other)

theorem direction : c.φ X ^ 3 ∣ (c.prod u:R) + p.lower c :=
  p.marked.third c

theorem residual :
    1 + p.lower c * p.upper c h = c.rev h (1 + reflect N p.entry * p.other) := by
  rw [lower,upper,map_add,map_one,map_mul,← c.reflected h p.marked.degree.le]
  congr 1
  rw [show (c.prod v:R) * c.φ p.entry *
      (↑(c.prod v)⁻¹ * ((c.rev h X)^N * c.rev h p.other)) =
      ↑(c.prod v) * (↑(c.prod v)⁻¹:R) *
      (c.φ p.entry * (c.rev h X)^N * c.rev h p.other) by ac_rfl,Units.mul_inv,one_mul]

theorem map_lower (g : R →+* S) :
    g (p.lower c) = p.lower (c.map g) := by
  rw [lower,map_mul,c.eval_prod]
  rfl

theorem map_upper (g : R →+* S) :
    g (p.upper c h) = p.upper (c.map g) (h.map g) := by
  have e (a : K[X]) : g (c.rev h a) = (c.map g).rev (h.map g) a :=
    DFunLike.congr_fun (c.rev_map h g) a
  simp only [upper,map_mul,map_pow,c.inv_prod,e]
end PivotPolys
end

end
end EPI.FastChain.Coarse
