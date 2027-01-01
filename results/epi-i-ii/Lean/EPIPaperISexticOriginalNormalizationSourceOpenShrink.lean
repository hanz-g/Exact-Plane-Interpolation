import EPIPaperISexticOriginalAbsoluteNormalizationModuleSequence

/-! The largest open in the original Q whose inverse image under the
actual, finite normalization is contained in a given source open. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K]

private abbrev Q := LiteralSexticQuotientProj K
private abbrev N := literalOriginalAbsoluteNormalization K
private abbrev n := literalOriginalAbsoluteNormalizationToQ K

def originalNormalizationBaseOfSourceOpen (V : (N K).Opens) : (Q K).Opens := by
  let _ : IsFinite (n K) := literalOriginalAbsoluteNormalizationToQ_isFinite K
  let C : Set (N K) := (V : Set (N K))ᶜ
  let f : N K → Q K := n K
  exact ⟨(f '' C)ᶜ, ((Scheme.Hom.isClosedMap (n K)) C V.isOpen.isClosed_compl).isOpen_compl⟩

theorem originalNormalizationBaseOfSourceOpen_mem_iff (V : (N K).Opens) (y : Q K) :
    y ∈ originalNormalizationBaseOfSourceOpen K V ↔
      ∀ x : N K, n K x = y → x ∈ V := by
  classical
  change y ∉ (fun x : N K => n K x) '' ((V : Set (N K))ᶜ) ↔ _
  constructor
  · intro hy x hx
    by_contra h
    exact hy ⟨x, h, hx⟩
  · intro h hy
    obtain ⟨x, hx, he⟩ := hy
    exact hx (h x he)

theorem originalNormalizationBaseOfSourceOpen_le_iff
    (U : (Q K).Opens) (V : (N K).Opens) :
    U ≤ originalNormalizationBaseOfSourceOpen K V ↔ n K ⁻¹ᵁ U ≤ V := by
  constructor
  · intro h x hx
    change n K x ∈ U at hx
    exact (originalNormalizationBaseOfSourceOpen_mem_iff K V (n K x)).mp (h hx) x rfl
  · intro h y hy
    exact (originalNormalizationBaseOfSourceOpen_mem_iff K V y).mpr fun x he =>
      h (show x ∈ n K ⁻¹ᵁ U from by
        change n K x ∈ U
        exact (congrArg (fun z : Q K => z ∈ U) he).mpr hy)

def originalNormalizationRestrictSourceSection (V : (N K).Opens) :
    Γ(N K, V) ⟶ Γ(N K, n K ⁻¹ᵁ originalNormalizationBaseOfSourceOpen K V) :=
  (N K).presheaf.map (homOfLE
    ((originalNormalizationBaseOfSourceOpen_le_iff K _ V).mp le_rfl)).op

end EPIPaperISexticProj
