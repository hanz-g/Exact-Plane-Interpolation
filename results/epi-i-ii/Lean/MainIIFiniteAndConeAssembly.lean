import BiranIIPhysicalGluing
import BiranIISameMarks

/-! Paper II. The equality case at one centre uses the specified coefficient charts and Čech
spaces. The all-degree cone transport is separate. The one-centre calculation alone gives no
unconditional cohomology identification on an arbitrary surface. -/
namespace PaperTwoEndpoints
open BiranII Module
noncomputable section
universe u
variable {K A : Type u} {L ι ρ : Type*} [Field K] [CharZero K]
  [CommRing A] [Algebra K A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
  [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
  (B : ρ → Type u) [∀ j, CommRing (B j)] [∀ j, Algebra K (B j)] [∀ j, Algebra (B j) L]
  [∀ j, IsScalarTower K (B j) L] [∀ j, Algebra.FiniteType K (B j)] (v : ρ → L) (hv : ∀ j, v j ≠ 0)
  [Fintype ι] [Uncountable K] [IsAlgClosed K] [Algebra.FiniteType K A] (p : A →ₐ[K] K) (n : ι → ℕ) {k : ℕ}

theorem physicalZeroRemainder
    (M : Type*) [Field M] [Algebra K M] [Algebra (planeRing K) M]
    [IsScalarTower K (planeRing K) M] [IsFractionRing (planeRing K) M] (sm : smoothLift K A) (dim : ∀ z : A →ₐ[K] K, dimensionTwo z)
    (t : framesCompatible (unmodifiedCover K A B v hv) (oldStalks K A B L))
    (h₂ : Subsingleton (cechHTwo (unmodifiedCover K A B v hv) (oldStalks K A B L)))
    (hc : critical (jetLength n) k)
    (hn : ∃ i, 0 < n i) (q : ι → K × K) (hq : Function.Injective q)
    (hi : finrank K (bubbleGlobal M n q (k-1)) = 0)
    (hb : Subsingleton (bubbleFirst M n q k))
    (ho : exactSpace K (physicalCentre B v hv p k) (cechEuler (unmodifiedCover K A B v hv) (oldStalks K A B L) - tri k))
    (matchLen : jetLength n = tri k) :
    principalOn (chartEval (fun z : A →ₐ[K] K => z)) (fun x : ι → A →ₐ[K] K =>
      Function.Injective x ∧ exactSpace K (cechZero (physicalChart B v hv n x))
        (cechEuler (unmodifiedCover K A B v hv) (oldStalks K A B L) - jetLength n)) := by
  apply BiranII.physical_gluing B v hv p n M sm dim t h₂ hc hn q hq hi hb ho
  intro ha
  exact False.elim (ha.not_ge matchLen.le)

/-- Concrete plane case of Theorem A in Paper II. At exactly matched length no hypothesis at
outer order k+1 is present anywhere in the telescope. -/
theorem planeZeroRemainder {F α β : Type*} [Field F] [CharZero F] [Fintype α] [Fintype β]
    (outer : α → ℕ) (r : α → F × F) (z : F × F)
    (inner : β → ℕ) (q : β → F × F) (D k : ℕ) (hq : Function.Injective q)
    (len : jetLength inner = tri k)
    (hi : planeDim inner q k = 0) (hb : planeExact inner q (k+1))
    (ho : centerExact outer r z (D+1) k) :
    genericExact F (Sum.elim outer inner) (D+1) := by
  have hc : critical (jetLength inner) k := by
    rw [len]
    exact ⟨le_rfl, by rw [tri_step]; omega⟩
  exact finite_replacement outer r z inner q D hq hc hi hb ho
    (fun ha => False.elim (ha.not_ge len.le))

/-- The image and compact-threshold conclusions of Paper II, Theorem B, conditional on the two
input cones. This formulation gives neither a uniform cutoff on the whole open cone nor a
smoothness assertion. -/
theorem coneImageAndSameMarks {F α β : Type*} [Field F] [CharZero F] [Uncountable F]
    [Fintype α] [Fintype β] [Nonempty β] :
    ∃ p : α ⊕ β → F × F, Function.Injective p ∧
      ∀ X : Set (α ⊕ Unit → ℝ), ∀ Y : Set (β → ℝ),
        asymptoticCone F X → asymptoticCone F Y →
        gluedCone X Y = (fun z => insertBlock z.1 z.2) '' (X ×ˢ Y) ∧
        asymptoticCone F (gluedCone X Y) ∧
        markedCone p (gluedCone X Y) := by
  obtain ⟨p,hp, ht⟩ := transport_same_marks (α := α) (ι := β) (K := F)
  exact ⟨p,hp,fun X Y hX hY => ⟨glued_image hX.1.1 hY.1.1,
    transport hX hY,ht X Y hX hY⟩⟩
end
end PaperTwoEndpoints
