import EPI.CuspQuartic

/-! Read the normal equation off the decic system for the quartic representing the second generator of the prescribed pencil. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

variable {p : K × K} {d m n : ℕ}

open EPI.Leading
variable {r : ℕ}

open EPI.Incidence.Coble.Torsion
variable {e : FieldOfDefinition →+* K}

open Module

theorem residual_ends {q : H 2 K} (t : f ∈ sections (site x) (systemClass d m n))
    (l : residualRelation x d m n f q) :
    x 0 ^ (d-m) * atStart (top m f) = pairs x ^ n * eval ![0,1] q ∧
    atEnd x (top m f) = eval ![1,0] q := by
  obtain ⟨F,h,rfl,z⟩ := l
  have u := at_origin t
  rw [trace_formula h u,mul_assoc (axis K ^ m)] at z
  have s := mul_left_cancel₀ (pow_ne_zero _ (axis_nonzero K)) z
  rw [← trace_start x u,← trace_end x u d,s,map_mul,map_mul,map_pow,map_pow,
    (endpoints_finite _).1,(endpoints_finite _).2,one_pow,one_mul]
  exact ⟨rfl,rfl⟩

def Probe (x : Point K) (f : R K) :=
  f ∈ sections (site x) quartic ∧ residualRelation x 4 2 1 f (quadratic 0 1)

theorem probe_exists [CharZero K] (e : FieldOfDefinition →+* K) :
    ∃ f, Probe (point e) f := by
  obtain ⟨B,h⟩ := quartic_equiv e
  have a : (quadratic 0 1 : H 2 K).IsHomogeneous 2 := by
    rw [quadratic,map_zero,zero_mul,zero_add,map_one,one_mul]
    have b : ((2 : H 2 K) * MvPolynomial.X 1^2).IsHomogeneous 2 := by
      rw [two_mul]
      exact (isHomogeneous_X_pow _ _).add (isHomogeneous_X_pow _ _)
    exact (isHomogeneous_X_pow _ _).add b
  obtain ⟨g,l⟩ := B.surjective ⟨_,a⟩
  exact ⟨_,g.property,by have t := h g;rw [l] at t;exact t⟩

theorem Probe.ends (a : Probe x f) :
    x 0 ^ 2 * atStart (top 2 f) = 2 * pairs x ∧ atEnd x (top 2 f) = 1 := by
  have t := residual_ends a.1 a.2
  simpa [quadratic,axis,map_ofNat,mul_comm] using t

theorem pairs_ne (e : FieldOfDefinition →+* K) : pairs (point e) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _i _ =>
    mul_ne_zero ((opens e).nonzero _) ((opens e).nonzero _)

theorem Probe.normal {g ℓ : R K} (a : Probe (point e) f)
    (t : g ∈ sections (site (point e)) relaxedTen) (y : top 3 g = ℓ * top 2 f) :
    2 * point e 0 ^ 5 * atStart ℓ = pairs (point e) ^ 2 * atEnd (point e) ℓ := by
  have h := exhausted e (show g ∈ sections _ (systemClass 10 3 3) from t) rfl
  change point e 0 ^ 7 * atStart (top 3 g) = pairs (point e)^3 * atEnd (point e) (top 3 g) at h
  rw [y,show atStart (ℓ * top 2 f) = atStart ℓ * atStart (top 2 f) from map_mul _ _ _,
    show atEnd (point e) (ℓ * top 2 f) = atEnd (point e) ℓ * atEnd (point e) (top 2 f)
      from map_mul _ _ _,a.ends.2,mul_one] at h
  apply mul_left_cancel₀ (pairs_ne e)
  calc
    _ = (2*pairs (point e)) * (point e 0 ^ 5 * atStart ℓ) := by ring
    _ = point e 0 ^ 7 * (atStart ℓ * atStart (top 2 f)) := by rw [← a.ends.1];ring
    _ = _ := h
    _ = _ := by ring

end
end EPI.Incidence.Coble.Cusp
