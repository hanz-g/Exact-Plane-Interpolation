import EPIPaperISexticOriginalCobleDVRSecondExtendingHomGenericRank

/-! Stronger exact original lattice-rank transfer: constrain the
image of extending morphisms, not every W section. The genuine
residue quotient has the same rank as the genuine generic fibre,
and its injection factors through any proved linear constraint
subspace of the actual polynomial readback. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u w
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K v d (d/6)
private abbrev H (d t : ℕ) := A K v t ⟶ B K v d
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K v) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K v)
private abbrev HW (d t : ℕ) := (AW K v).obj (A K v t) ⟶ (AW K v).obj (B K v d)
private abbrev L := FractionRing (PowerSeries K)
private abbrev j := (originalCobleDVRSecondGenericOpen K v).ι
private abbrev G (d t : ℕ) := (A K v t).restrict (j K v) ⟶ (B K v d).restrict (j K v)

theorem original_coble_actual_generic_rank_le_extending_image_constraint
    (d t : ℕ) {V : Type w} [AddCommGroup V] [Module K V] (S : Submodule K V)
    (hS : FiniteDimensional K S)
    (hW : letI := originalCobleExtensionWHomModule K v d t
      FiniteDimensional K (HW K v d t))
    (f : letI := originalCobleExtensionWHomModule K v d t
      HW K v d t →ₗ[K] V)
    (hf : Function.Injective f)
    (hImage : ∀ m : H K v d t, f ((AW K v).map m) ∈ S) :
    letI := originalCobleExtendingGenericFractionModule K v d (d/6) t
    FiniteDimensional (L K) (G K v d t) ∧ Module.finrank (L K) (G K v d t) ≤ Module.finrank K S := by
  let _ := originalCobleExtensionHomModule K v d t
  let _ := originalCobleExtensionWHomModule K v d t
  let _ := originalCobleExtendingGenericFractionModule K v d (d/6) t
  let _ : FiniteDimensional K S := hS
  let T := originalCobleExtensionHomTauLinear K v d t
  let q := originalCobleExtensionHomWQuotientLinear K v d t
  let r : (H K v d t ⧸ T.range) →ₗ[K] V := f.comp q
  have hr (x : H K v d t ⧸ T.range) : r x ∈ S := by
    obtain ⟨m,rfl⟩ := Submodule.Quotient.mk_surjective T.range x
    change f (q (Submodule.Quotient.mk m)) ∈ S
    rw [originalCobleExtensionHomWQuotientLinear_on_representative]
    exact hImage m
  let e : (H K v d t ⧸ T.range) →ₗ[K] S := r.codRestrict S hr
  have he : Function.Injective e := by
    intro x y h
    exact (hf.comp (originalCobleExtensionHomWQuotientLinear_injective K v d t))
      (congrArg Subtype.val h)
  obtain ⟨hG,hEq,_⟩ := originalCoble_extending_Hom_generic_finrank_le_actual_W K v d t hW
  exact ⟨hG,hEq.le.trans (LinearMap.finrank_le_finrank_of_injective (f := e) he)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
