import BiranIIOriginalFiniteFin3OrdinaryVeryGeneralHZero
import EPIPaperIITransportDiffeomorphism

/-! II.B on three fixed projective surfaces, simultaneous in the cones, weights and degrees. -/

namespace BiranII.Transport
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Scheme.Modules
open BiranII
open BiranII.OriginalFiniteFirstCanonicalPolynomialReadback
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.NativeIdealLineMultiplication
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPI.ActualPolynomialPlaneOrdinaryHZeroAllSystems
open EPI.CobleVeryGeneralSystems EPI.CobleOneVeryGeneralMarkedConfiguration
open EPIShared.ActualAtSitesMatrix
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
open BiranII.OriginalFiniteFin3OrdinaryVeryGeneralHZero
universe u v w
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type u} [Field K] {α : Type w} [Fintype α] {ι : Type v} [Fintype ι]

section
/-! An exact cone on one fixed projective blowup and the jet version are equivalent on a universal marking. -/
def hZero (p : ι → K × K) (n : ι → ℕ) (D : ℕ) : Prop :=
  let Y := (originalFiniteProjectiveCenter p).blowup
  let _ : Y.Over (Spec (CommRingCat.of K)) := ⟨(originalFiniteProjectiveCenter p).blowupToBase ≫ Proj.toSpecCoeff (grade K)⟩
  let Q := originalFiniteProjectiveWeightedLine p n (D : ℤ)
  Module.finrank K Γ(Q,⊤) = tri (D+1) - jetLength n

def onSurface (p : ι → K × K) (S : Set (ι → ℝ)) (M : ℝ) : Prop :=
  ∀ n : ι → ℕ, (∀ i, 0 < n i) → M ≤ radius (realOrders n) →
    unitOrder (realOrders n) ∈ S → ∀ D : ℕ, hZero p n D

def surfaceCone (p : ι → K × K) (X : Set (ι → ℝ)) : Prop :=
  X.Nonempty ∧ sphereOpen X ∧ ∀ S, IsCompact S → S ⊆ X → ∃ M, onSurface p S M

variable [CharZero K] {p : ι → K × K}

theorem exact_iff (g : ActualFin3AllSystems p) (n : ι → ℕ) (D : ℕ) :
    hZero p n D ↔ genericExact K n (D+1) := by
  let Y := (originalFiniteProjectiveCenter p).blowup
  let _ : Y.Over (Spec (CommRingCat.of K)) := ⟨(originalFiniteProjectiveCenter p).blowupToBase ≫ Proj.toSpecCoeff (grade K)⟩
  obtain ⟨⟨e⟩,_,_,h⟩ := g n D
  refine ⟨fun t => generic_of_one n p _ ?_,h⟩
  exact e.finrank_eq.symm.trans t

theorem throughout_iff (g : ActualFin3AllSystems p) (S : Set (ι → ℝ)) (M : ℝ) :
    onSurface p S M ↔ exactThroughout K S M :=
  forall_congr' fun n => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun D => exact_iff g n D

theorem cone_iff (g : ActualFin3AllSystems p) (X : Set (ι → ℝ)) :
    surfaceCone p X ↔ X.Nonempty ∧ asymptoticCone K X := by
  unfold surfaceCone asymptoticCone
  simp_rw [throughout_iff g]
end

section
/-! A countable exceptional family works at every weight and degree. Fixed surface forms of Theorem II.B. -/
def fullLocus (p : ι → K × K) : Prop :=
  Function.Injective p ∧ ActualFin3AllSystems p

theorem dense_markings (K : Type u) [Field K] [CharZero K] (ι : Type v) [Fintype ι] :
    ∃ f : SystemIndex ι → GenericMarkRing K (ι := ι),
      (∀ j, f j ≠ 0) ∧
      Dense {x : PrimeSpectrum (GenericMarkRing K (ι := ι)) |
        ∀ j, x ∈ PrimeSpectrum.basicOpen (f j)} ∧
      ∀ (L : Type u) [Field L] (e : K →+* L) (p : ι → L × L),
        (∀ j, MvPolynomial.eval₂Hom e (components p) (f j) ≠ 0) → fullLocus p := by
  obtain ⟨f,hf,hd,h⟩ := actual_original_Fin3_very_general_all_systems K ι
  exact ⟨f,hf,hd,fun L _ e p a => (h L e p a).2⟩

theorem choose_marking (K : Type u) [Field K] [CharZero K] [Uncountable K]
    (ι : Type v) [Fintype ι] : ∃ p : ι → K × K, fullLocus p := by
  obtain ⟨p,_,h⟩ := exists_one_actual_original_Fin3_very_general_all_systems K (ι := ι)
  exact ⟨p,h⟩

variable [CharZero K] [Nonempty ι] {X : Set (α ⊕ Unit → ℝ)} {Y : Set (ι → ℝ)}
  {p : α ⊕ Unit → K × K} {q : ι → K × K} {r : α ⊕ ι → K × K}

theorem on_blowups (hp : fullLocus p) (hq : fullLocus q) (hr : fullLocus r)
    (hx : surfaceCone p X) (hy : surfaceCone q Y) :
    OpenCones093 K X Y ∧ surfaceCone r (gluedCone X Y) ∧
    ∀ S : Set (α ⊕ ι → ℝ), IsCompact S → S ⊆ gluedCone X Y →
      ∃ A : Set (α ⊕ Unit → ℝ), IsCompact A ∧ A ⊆ X ∧
      ∃ Mr Ms a δ : ℝ, 0 < a ∧ 0 < δ ∧
        onSurface p A Mr ∧ onSurface q (peelBlock '' S) Ms ∧
        (∀ z ∈ S, a ≤ collapse z (.inr ())) ∧
        (∀ z ∈ S, holdsTube A δ (collapse z)) ∧
        onSurface r S (incomingThreshold ι Mr Ms a δ) ∧
        onSurface r S (Chord.threshold ι Mr Ms a δ) := by
  obtain ⟨ex,h⟩ := (cone_iff hp.2 _).mp hx
  obtain ⟨ey,g⟩ := (cone_iff hq.2 _).mp hy
  have b := theoremB093 h g ex ey
  refine ⟨b,(cone_iff hr.2 _).mpr ⟨b.1,b.2.1⟩,?_⟩
  simp_rw [throughout_iff hp.2,throughout_iff hq.2,throughout_iff hr.2]
  exact b.2.2.2.2.2.2
end

section
/-! Choose three very general marked projective planes before either cone or compact subset is specified. -/
theorem simultaneousB093 (K : Type u) [Field K] [CharZero K] [Uncountable K]
    (α : Type w) [Fintype α] (ι : Type v) [Fintype ι] [Nonempty ι] :
    ∃ (p : α ⊕ Unit → K × K) (q : ι → K × K) (r : α ⊕ ι → K × K),
      fullLocus p ∧ fullLocus q ∧ fullLocus r ∧
      ∀ (X : Set (α ⊕ Unit → ℝ)) (Y : Set (ι → ℝ)),
        surfaceCone p X → surfaceCone q Y →
        OpenCones093 K X Y ∧ surfaceCone r (gluedCone X Y) ∧
        ∀ S : Set (α ⊕ ι → ℝ), IsCompact S → S ⊆ gluedCone X Y →
          ∃ A : Set (α ⊕ Unit → ℝ), IsCompact A ∧ A ⊆ X ∧
          ∃ Mr Ms a δ : ℝ, 0 < a ∧ 0 < δ ∧
            onSurface p A Mr ∧ onSurface q (peelBlock '' S) Ms ∧
            (∀ z ∈ S, a ≤ collapse z (.inr ())) ∧
            (∀ z ∈ S, holdsTube A δ (collapse z)) ∧
            ∀ M, Chord.threshold ι Mr Ms a δ ≤ M → onSurface r S M := by
  obtain ⟨p,hp⟩ := choose_marking K (α ⊕ Unit)
  obtain ⟨q,hq⟩ := choose_marking K ι
  obtain ⟨r,hr⟩ := choose_marking K (α ⊕ ι)
  refine ⟨p,q,r,hp,hq,hr,?_⟩
  intro X Y hx hy
  obtain ⟨h,c,f⟩ := on_blowups hp hq hr hx hy
  refine ⟨h,c,?_⟩
  intro S hS hU
  obtain ⟨A,u,b,Mr,Ms,a,δ,ha,hδ,o,i,w,g,_,e⟩ := f S hS hU
  exact ⟨A,u,b,Mr,Ms,a,δ,ha,hδ,o,i,w,g,fun _ t _ v l => e _ v (t.trans l)⟩
end

end
end BiranII.Transport
