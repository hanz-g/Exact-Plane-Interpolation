import EPISharedTwistedFractions
import EPISharedHomogeneousNumerators
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen
import Mathlib.RingTheory.MvPolynomial.Ideal
import EPIPaperISexticOriginalSourceStandardCharts

/-! Paper I, Lemma 2.4. The literal binary projective normalization has the genuine polynomial
H⁰(O(d)) sections. Adapt the verified original Fin 3 native chart-fraction proof to the two
literal coordinate opens, using the existing exact binary cover. The input and output are the
original binary Proj, not an abstract equivalent model. This provides the missing actual
quadratic witness whenever the true H⁰(O(2)) image is proper. -/

open AlgebraicGeometry CategoryTheory Opposite

universe u
namespace EPIPaperI.OriginalBinaryPolynomialTwisting
noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Poly (K : Type u) [Field K] := MvPolynomial (Fin 2) K
abbrev grading (K : Type u) [Field K] := EPIPaperISexticProj.grade K
abbrev binaryProj (K : Type u) [Field K] : Scheme.{u} := Proj (grading K)
abbrev coord (K : Type u) [Field K] (i : Fin 2) : Poly K := MvPolynomial.X i
abbrev chart (K : Type u) [Field K] (i : Fin 2) : (binaryProj K).Opens :=
  Proj.basicOpen (grading K) (coord K i)
abbrev twist (K : Type u) [Field K] (d : ℕ) : (binaryProj K).Modules :=
  Proj.twistingSheaf (grading K) (d : ℤ)

/-- A true degree-d fraction on D₊(Xᵢ), presented by an Xᵢ-power and
a numerator whose homogeneous degree is that denominator degree plus d. -/
structure ChartFraction (K : Type u) [Field K] (d : ℕ) (i : Fin 2) where
  exponent : ℕ
  numerator : grading K (exponent + d)

/-- The actual Tau Ceti section represented by the fraction on a subopen
of the selected exact standard chart. -/
def ChartFraction.sectionOn {K : Type u} [Field K] {d : ℕ} {i : Fin 2}
    (p : ChartFraction K d i) (V : (binaryProj K).Opens) (hV : V ≤ chart K i) :
    Γ(twist K d, V) :=
  EPI.Shared.Twist.fraction (d := d) i p.exponent p.numerator V hV

theorem ChartFraction.sectionOn_restrict {K : Type u} [Field K] {d : ℕ} {i : Fin 2}
    (p : ChartFraction K d i) {V W : (binaryProj K).Opens} (hV : V ≤ chart K i) (j : W ⟶ V) :
    (twist K d).presheaf.map j.op (p.sectionOn V hV) = p.sectionOn W (j.le.trans hV) :=
  Proj.twistingSheaf.ext fun _ => rfl

/-- Existence of an original Xᵢ-power fraction, directly from the pinned
standard-open theorem. -/
theorem chartFraction_exists {K : Type u} [Field K] {d : ℕ} (i : Fin 2)
    (s : Γ(twist K d, chart K i)) :
    ∃ p : ChartFraction K d i, s = p.sectionOn (chart K i) le_rfl := by
  obtain ⟨k,r,h⟩ := EPI.Shared.Twist.exists_fraction (d := d) i s
  exact ⟨⟨k,r⟩,h⟩

/-- Actual restriction of an original projective global section to its
specified native standard open. -/
def globalRestriction {K : Type u} [Field K] {d : ℕ} (i : Fin 2)
    (s : Γ(twist K d, (⊤ : (binaryProj K).Opens))) : Γ(twist K d, chart K i) :=
  (twist K d).presheaf.map (homOfLE (le_top : chart K i ≤ ⊤)).op s

/-- The two chosen native chart expressions for the same actual global
section have equal cross-products in the polynomial ring, not merely
after localization. -/
theorem globalFractions_cross {K : Type u} [Field K] {d : ℕ} {i j : Fin 2}
    (s : Γ(twist K d, (⊤ : (binaryProj K).Opens)))
    (p : ChartFraction K d i) (q : ChartFraction K d j)
    (hp : globalRestriction i s = p.sectionOn (chart K i) le_rfl)
    (hq : globalRestriction j s = q.sectionOn (chart K j) le_rfl) :
    coord K j ^ q.exponent * (p.numerator : Poly K) =
      coord K i ^ p.exponent * (q.numerator : Poly K) :=
  EPI.Shared.Twist.cross (d := d) s i j p.exponent q.exponent p.numerator q.numerator hp hq

/-- Choose compatible chart fractions and cancel the denominator on the first chart. -/
theorem globalChartFractions {K : Type u} [Field K] (d : ℕ)
    (s : Γ(twist K d, (⊤ : (binaryProj K).Opens))) :
    ∃ p : (i : Fin 2) → ChartFraction K d i,
      (∀ i, globalRestriction i s = (p i).sectionOn (chart K i) le_rfl) ∧
      (∀ i j, coord K j ^ (p j).exponent * ((p i).numerator : Poly K) =
        coord K i ^ (p i).exponent * ((p j).numerator : Poly K)) ∧
      coord K 0 ^ (p 0).exponent ∣ ((p 0).numerator : Poly K) := by
  classical
  choose p hp using fun i : Fin 2 ↦ chartFraction_exists i (globalRestriction i s)
  have hc (i j : Fin 2) := globalFractions_cross s (p i) (p j) (hp i) (hp j)
  exact ⟨p, hp, hc,
    EPI.Shared.Twist.cancel (i := (0 : Fin 2)) (j := 1) (by decide) (hc 0 1)⟩



/-- The two literal coordinate opens cover the original polynomial Proj. -/
theorem nativeCoordinateCharts_cover (K : Type u) [Field K] :
    (⨆ i : Fin 2, chart K i) = (⊤ : (binaryProj K).Opens) :=
  EPIPaperISexticProj.literalOriginalSource_standardCover K

/-- The chart numerators come from one homogeneous polynomial of degree d. -/
theorem globalCommonHomogeneousWitness {K : Type u} [Field K] (d : ℕ)
    (s : Γ(twist K d, (⊤ : (binaryProj K).Opens))) :
    ∃ (p : (i : Fin 2) → ChartFraction K d i) (F : grading K d),
      (∀ i, globalRestriction i s = (p i).sectionOn (chart K i) le_rfl) ∧
      (∀ i, ((p i).numerator : Poly K) = coord K i ^ (p i).exponent * (F : Poly K)) ∧
      Proj.toTwistingSheaf (grading K) (rfl : (d : ℤ) = d) (⊤ : (binaryProj K).Opens) F = s := by
  obtain ⟨p, hp, hc, hd⟩ := globalChartFractions d s
  obtain ⟨F, hnum⟩ := EPI.Shared.common_homogeneous_numerator (K := K) d
    (fun i => (p i).exponent) (fun i => (p i).numerator) 0 (hc 0) hd
  exact ⟨p, F, hp, hnum, EPI.Shared.Twist.glue (d := d) s
    (fun i => (p i).exponent) (fun i => (p i).numerator) hp F hnum⟩

/-- Every global section of O(d) for d ≥ 0 comes from a homogeneous polynomial. -/
theorem globalToTwistingSheaf_surjective (K : Type u) [Field K] (d : ℕ) :
    Function.Surjective
      (Proj.toTwistingSheaf (grading K) (rfl : (d : ℤ) = d) (⊤ : (binaryProj K).Opens)) := by
  intro s
  obtain ⟨_, F, _, _, h⟩ := globalCommonHomogeneousWitness d s
  exact ⟨F, h⟩

/-- In particular the original quadratic forms exhaust the actual
global sections of O(2) on the very same binary Proj. -/
theorem original_binary_quadratic_global_surjective (K : Type u) [Field K] :
    Function.Surjective
      (Proj.toTwistingSheaf (grading K) (rfl : ((2 : ℕ) : ℤ) = (2 : ℤ))
        (⊤ : (binaryProj K).Opens)) :=
  globalToTwistingSheaf_surjective K 2

/-- Any proper actual global-section image misses a literal original
quadratic. This keeps the exact section, hence can be fed to the
native H⁰(N(2)) proper pencil comparison. -/
theorem original_binary_missing_literal_quadratic (K : Type u) [Field K]
    {A : Type*} (f : A → Γ(twist K 2,(⊤ : (binaryProj K).Opens)))
    (h : ¬ Function.Surjective f) :
    ∃ (Q : Poly K) (hQ : Q ∈ grading K 2),
      ¬ ∃ z : A, f z =
        Proj.toTwistingSheaf (grading K) (rfl : ((2 : ℕ) : ℤ) = (2 : ℤ)) ⊤ ⟨Q,hQ⟩ := by
  classical
  have h' : ¬ ∀ s : Γ(twist K 2,(⊤ : (binaryProj K).Opens)), ∃ z : A, f z = s := h
  obtain ⟨s,hs⟩ := not_forall.mp h'
  obtain ⟨Q,hQ⟩ := original_binary_quadratic_global_surjective K s
  refine ⟨Q.1,Q.2,?_⟩
  rintro ⟨z,hz⟩
  exact hs ⟨z,hz.trans hQ⟩


end
end EPIPaperI.OriginalBinaryPolynomialTwisting
