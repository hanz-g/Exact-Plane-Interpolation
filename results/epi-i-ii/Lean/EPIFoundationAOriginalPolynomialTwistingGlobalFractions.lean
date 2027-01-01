import EPISharedTwistedFractions
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen
import Mathlib.RingTheory.MvPolynomial.Ideal

open AlgebraicGeometry CategoryTheory Opposite

universe u
namespace EPIFoundationA.OriginalPolynomialTwisting
noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Poly (K : Type u) [Field K] := MvPolynomial (Fin 3) K
abbrev grading (K : Type u) [Field K] := MvPolynomial.homogeneousSubmodule (Fin 3) K
abbrev plane (K : Type u) [Field K] : Scheme.{u} := Proj (grading K)
abbrev coord (K : Type u) [Field K] (i : Fin 3) : Poly K := MvPolynomial.X i
abbrev chart (K : Type u) [Field K] (i : Fin 3) : (plane K).Opens :=
  Proj.basicOpen (grading K) (coord K i)
abbrev twist (K : Type u) [Field K] (d : ℕ) : (plane K).Modules :=
  Proj.twistingSheaf (grading K) (d : ℤ)

/-- A true degree-d fraction on D₊(Xᵢ), presented by an Xᵢ-power and
a numerator whose homogeneous degree is that denominator degree plus d. -/
structure ChartFraction (K : Type u) [Field K] (d : ℕ) (i : Fin 3) where
  exponent : ℕ
  numerator : grading K (exponent + d)

/-- The actual Tau Ceti section represented by the fraction on a subopen
of the selected exact standard chart. -/
def ChartFraction.sectionOn {K : Type u} [Field K] {d : ℕ} {i : Fin 3}
    (p : ChartFraction K d i) (V : (plane K).Opens) (hV : V ≤ chart K i) :
    Γ(twist K d, V) :=
  EPI.Shared.Twist.fraction (d := d) i p.exponent p.numerator V hV

theorem ChartFraction.sectionOn_restrict {K : Type u} [Field K] {d : ℕ} {i : Fin 3}
    (p : ChartFraction K d i) {V W : (plane K).Opens} (hV : V ≤ chart K i) (j : W ⟶ V) :
    (twist K d).presheaf.map j.op (p.sectionOn V hV) = p.sectionOn W (j.le.trans hV) :=
  Proj.twistingSheaf.ext fun _ => rfl

/-- Existence of an original Xᵢ-power fraction, directly from the pinned
standard-open theorem. -/
theorem chartFraction_exists {K : Type u} [Field K] {d : ℕ} (i : Fin 3)
    (s : Γ(twist K d, chart K i)) :
    ∃ p : ChartFraction K d i, s = p.sectionOn (chart K i) le_rfl := by
  obtain ⟨k,r,h⟩ := EPI.Shared.Twist.exists_fraction (d := d) i s
  exact ⟨⟨k,r⟩,h⟩

/-- Actual restriction of an original projective global section to its
specified native standard open. -/
def globalRestriction {K : Type u} [Field K] {d : ℕ} (i : Fin 3)
    (s : Γ(twist K d, (⊤ : (plane K).Opens))) : Γ(twist K d, chart K i) :=
  (twist K d).presheaf.map (homOfLE (le_top : chart K i ≤ ⊤)).op s

/-- The two chosen native chart expressions for the same actual global
section have equal cross-products in the polynomial ring, not merely
after localization. -/
theorem globalFractions_cross {K : Type u} [Field K] {d : ℕ} {i j : Fin 3}
    (s : Γ(twist K d, (⊤ : (plane K).Opens)))
    (p : ChartFraction K d i) (q : ChartFraction K d j)
    (hp : globalRestriction i s = p.sectionOn (chart K i) le_rfl)
    (hq : globalRestriction j s = q.sectionOn (chart K j) le_rfl) :
    coord K j ^ q.exponent * (p.numerator : Poly K) =
      coord K i ^ p.exponent * (q.numerator : Poly K) :=
  EPI.Shared.Twist.cross (d := d) s i j p.exponent q.exponent p.numerator q.numerator hp hq

/-- Choose compatible chart fractions and cancel the denominator on the first chart. -/
theorem globalChartFractions {K : Type u} [Field K] (d : ℕ)
    (s : Γ(twist K d, (⊤ : (plane K).Opens))) :
    ∃ p : (i : Fin 3) → ChartFraction K d i,
      (∀ i, globalRestriction i s = (p i).sectionOn (chart K i) le_rfl) ∧
      (∀ i j, coord K j ^ (p j).exponent * ((p i).numerator : Poly K) =
        coord K i ^ (p i).exponent * ((p j).numerator : Poly K)) ∧
      coord K 0 ^ (p 0).exponent ∣ ((p 0).numerator : Poly K) := by
  classical
  choose p hp using fun i : Fin 3 ↦ chartFraction_exists i (globalRestriction i s)
  have hc (i j : Fin 3) := globalFractions_cross s (p i) (p j) (hp i) (hp j)
  exact ⟨p, hp, hc,
    EPI.Shared.Twist.cancel (i := (0 : Fin 3)) (j := 1) (by decide) (hc 0 1)⟩

end
end EPIFoundationA.OriginalPolynomialTwisting
