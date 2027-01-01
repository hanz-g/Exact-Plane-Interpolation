import EPIEllipticLocalSum

/-! Change of frame at an arbitrary finite list of jets. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open PowerSeries
variable {S : Type*} [Field S] [CharZero S] {n j k : ℕ} {N : ℤ} {r : ℕ → ℤ}
  {P : Sˣ} {ξ : S} {c : ℤ → ℤ → S}

variable {G : PowerSeries (PowerSeries S)}

omit [CharZero S] in
theorem flat_dvd (x : ℕ → PowerSeries S) :
    FlatJet n r x ↔ ∀ j ≤ n, X ^ (r j).toNat ∣ x j := by
  simp only [FlatJet,X_pow_dvd_iff,Int.lt_toNat]

omit [CharZero S] in
theorem flat_unit (x : ℕ → PowerSeries S) {a : PowerSeries S} (u : IsUnit a) :
    FlatJet n r (fun i => a * x i) ↔ FlatJet n r x := by
  simp only [flat_dvd,u.dvd_mul_left]

variable [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]

theorem Represents.vanish (h : Represents n N P ξ c G) (r : ℕ → ℤ) :
    Vanish n N r P ξ c ↔ FlatJet n r (fun j => coeff j G) := by
  have a : IsUnit (waveExp S (-N)) := by
    rw [isUnit_iff_constantCoeff,waveStart]
    exact isUnit_one
  rw [← flat_unit _ a]
  constructor
  · intro v j b k d
    have z := (h.raw b k).unique (v j b k d)
    exact (mul_eq_zero.mp z).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  intro u j b k d
  have z := h.raw b k
  rw [u j b k d,zero_mul] at z
  exact z

theorem Represents.local_iff {x : ℕ → PowerSeries S} {a g : PowerSeries (PowerSeries S)}
    (h : Represents n N P ξ c (evaluateFrame a g n x)) (b : LocalChange a g)
    (s : Stair n r) :
    Vanish n N r P ξ c ↔ FlatJet n r x := by
  rw [h.vanish,b.jet_iff s]

end
end EPI.Elliptic
