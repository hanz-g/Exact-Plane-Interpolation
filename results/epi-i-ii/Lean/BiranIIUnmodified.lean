import BiranIICechBlowup

/-! Compute h⁰ of the unmodified atlas using local coefficients. -/
namespace BiranII
noncomputable section
variable {L ρ : Type*} [Field L]
  (K A : Type*) [Field K] [Algebra K L] [CommRing A] [Algebra K A]
  [Algebra A L] [IsScalarTower K A L]
  (B : ρ → Type*) [∀ j, CommRing (B j)] [∀ j, Algebra K (B j)] [∀ j, Algebra (B j) L]
  [∀ j, IsScalarTower K (B j) L] (v : ρ → L) (hv : ∀ j, v j ≠ 0)

def unmodifiedCover : Option ρ → CoefficientChart K L
  | none => ordinaryCoefficient K A 1 one_ne_zero
  | some j => ordinaryCoefficient K (B j) (v j) (hv j)

theorem old_legs :
    Submodule.map (fieldEmbedding K A L) (oldSpace (A := A) (sideSections B K v)) =
      legSections (unmodifiedCover K A B v hv) := by
  ext z
  rw [Submodule.mem_map,mem_legs]
  constructor
  · rintro ⟨a,ha,rfl⟩
    change fieldEmbedding K A L a ∈ sideSections B K v at ha
    rw [sideSections,Submodule.mem_iInf] at ha
    intro i
    cases i with
    | none =>
      change fieldEmbedding K A L a * 1 ∈ LinearMap.range (fieldEmbedding K A L)
      rw [mul_one]
      exact ⟨a,rfl⟩
    | some j => exact ha j
  intro h
  have e : z * 1 ∈ LinearMap.range (fieldEmbedding K A L) := h none
  rw [mul_one] at e
  obtain ⟨a,rfl⟩ := e
  refine ⟨a,?_,rfl⟩
  change fieldEmbedding K A L a ∈ sideSections B K v
  rw [sideSections,Submodule.mem_iInf]
  exact fun j => h (some j)

theorem old_equiv [IsFractionRing A L] :
    Nonempty (oldSpace (A := A) (sideSections B K v) ≃ₗ[K]
      cechZero (unmodifiedCover K A B v hv)) := by
  obtain ⟨f⟩ := cech_equiv (unmodifiedCover K A B v hv)
  rw [← old_legs] at f
  have hi : Function.Injective (fieldEmbedding K A L) := IsFractionRing.injective A L
  exact ⟨(Submodule.equivMapOfInjective _ hi _).trans f⟩

end
end BiranII
