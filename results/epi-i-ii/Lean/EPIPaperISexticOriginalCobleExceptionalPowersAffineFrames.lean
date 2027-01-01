import EPIPaperISexticOriginalCobleExceptionalRegularAtlas

/-! Present the already checked actual old exceptional equations on
affine opens of the actual ambient scheme, retaining the same equation
for every actual power, with no named Cartier import. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev Y := OriginalCobleGluedOldArm K
private abbrev J := originalCobleOldExceptionalIdeal K

/-- On the same actual old scheme, all powers of the genuine original
exceptional ideal have regular principal equations near every point. -/
theorem originalCobleOldExceptionalPowers_regular_principal_on_ambient (x : Y K) :
    ∃ W : (Y K).affineOpens, x ∈ W.val ∧
      ∃ a : Γ(Y K,W.val), ∀ t : ℕ,
        IsSMulRegular Γ(Y K,W.val) (a ^ t) ∧
        ((J K)^t).ideal W = Ideal.span (Set.singleton (a ^ t)) := by
  obtain ⟨Z,hZ,f,hf,⟨z,hz⟩,a,ha,hJ⟩ := originalCobleOldExceptional_has_regular_principal_equations K x
  let _ : IsAffine Z := hZ
  let _ : IsOpenImmersion f := hf
  let A : Z.affineOpens := ⟨⊤, isAffineOpen_top Z⟩
  let W : (Y K).affineOpens := ⟨f ''ᵁ A.val, A.property.image_of_isOpenImmersion f⟩
  let e : Γ(Z,A.val) ≃+* Γ(Y K,W.val) := (f.appIso A.val).commRingCatIsoToRingEquiv.symm
  let q := e.toRingHom
  have h₀ : ((J K).comap f).ideal A = Ideal.span (Set.singleton a) := by
    rw [hJ]
    simp [A]
    rfl
  have hc : ((J K).comap f).ideal A = ((J K).ideal W).comap q :=
    ideal_comap_of_isOpenImmersion (J K) f A
  have hmap : (((J K).comap f).ideal A).map q = (J K).ideal W :=
    (congrArg (Ideal.map q) hc).trans (Ideal.map_comap_of_surjective q e.surjective _)
  have h₁ : (J K).ideal W = Ideal.span (Set.singleton (e a)) := by
    calc
      _ = (((J K).comap f).ideal A).map q := hmap.symm
      _ = (Ideal.span (Set.singleton a)).map q := congrArg (Ideal.map q) h₀
      _ = _ := by
        rw [Ideal.map_span]
        exact congrArg _ (Set.image_singleton (f := q) (a := a))
  have he : IsSMulRegular Γ(Y K,W.val) (e a) := by
    intro b c hbc
    apply e.symm.injective
    apply ha
    simpa only [smul_eq_mul,map_mul,e.symm_apply_apply] using congrArg e.symm hbc
  refine ⟨W,⟨z,Opens.mem_top z,hz⟩,e a,fun t => ⟨he.pow t,?_⟩⟩
  calc
    ((J K)^t).ideal W = ((J K).ideal W)^t := rfl
    _ = (Ideal.span (Set.singleton (e a)))^t := congrArg (fun I : Ideal Γ(Y K,W.val) => I^t) h₁
    _ = _ := Ideal.span_singleton_pow (e a) t

end EPIPaperISexticProj.E0AlgebraicSpecialization
