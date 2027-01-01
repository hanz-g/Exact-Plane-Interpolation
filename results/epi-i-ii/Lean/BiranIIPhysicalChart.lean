import BiranIIOutsideSection
import BiranIIIsolatedChart

/-! Čech coefficients for a genuine simultaneous cover: a
    localized Rees chart has one centre only, all remaining
    charts are distinguished opens disjoint from every centre. -/
namespace BiranII
noncomputable section
universe u
variable {K A : Type u} {L ι ρ : Type*} [Field K] [CommRing A] [Algebra K A]
  [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
  (B : ρ → Type u) [∀ j, CommRing (B j)] [∀ j, Algebra K (B j)] [∀ j, Algebra (B j) L]
  [∀ j, IsScalarTower K (B j) L] (v : ρ → L) (hv : ∀ j, v j ≠ 0)
  (n : ι → ℕ) (x : ι → A →ₐ[K] K)

abbrev physicalLabel (L : Type*) [Field L] [Algebra A L] [∀ j, Algebra (B j) L] :=
  isolatedLabel x ⊕ (Σ j, outsideLabel x (B j) L)

def physicalChart : physicalLabel B x L → CoefficientChart K L :=
  Sum.elim (isolatedChart x n) (fun t => regularLeg K t.2.val (v t.1) (hv t.1))

theorem physical_legs (z : L) :
    z ∈ legSections (physicalChart B v hv n x) ↔
      simultaneousOrder x n z ∧ ∀ j, outsideSection x (B j) (v j) z := by
  rw [mem_legs,← isolated_legs,mem_legs]
  refine ⟨fun h => ⟨fun t => h (.inl t),fun j t => h (.inr ⟨j,t⟩)⟩,?_⟩
  rintro ⟨h,g⟩ (t|⟨j,s⟩)
  · exact h t
  exact g j s

variable [CharZero K] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  [Uncountable K] [IsAlgClosed K] [Algebra.FiniteType K A] [∀ j, Algebra.FiniteType K (B j)]
  [Fintype ι] [Nonempty ι]

theorem physical_agrees (hx : Function.Injective x) (sm : smoothLift K A)
    (dim : ∀ p : A →ₐ[K] K, dimensionTwo p)
    (t : ∀ j, regularTransition (K := K) A (B j) (v j)) :
    legSections (physicalChart B v hv n x) = upstairs id (sideSections B K v) n x := by
  ext z
  rw [physical_legs,simultaneous_iff x n hx sm dim,mem_upstairs,sideSections,Submodule.mem_iInf]
  constructor
  · rintro ⟨h,h'⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨a,_,ha⟩ := (smooth_descent (x i) (affine_separates (K := K)) sm dim _ z).mp (h i)
    exact ⟨fun j => outside_descent x (v j) (t j) ⟨a,ha⟩ (h' j),h⟩
  rintro ⟨h,h'⟩
  exact ⟨h',fun j => outside_lift x (v j) (h j)⟩

end
end BiranII
