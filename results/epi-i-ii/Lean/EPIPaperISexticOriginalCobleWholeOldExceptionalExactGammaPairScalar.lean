import EPIPaperISexticOriginalCobleOldMarkedExceptionalActualKPointConstants
import EPIPaperISexticOriginalCobleOldExceptionalFibreActualLeft
import EPIPaperISexticOriginalGammaOldExceptionalIntersectionOverK

/-! The two points here are the literal first and second factors of
the actual Γ∩E_i≅Spec(K×K), then the true projection to the whole old
exceptional fibre. A regular function on that fibre gives the same
scalar at both ordered points. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev idx (i : Fin 10) := originalCobleFinTenOrder i
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (idx i)
private abbrev π := originalCobleGluedOldProjection K
private abbrev m (i : Fin 10) := originalCobleGluedOldMarkedPlaneFieldPoint K (idx i)
private abbrev toE (i : Fin 10) :=
  pullback.snd (originalCobleActualStrictTransformInclusion K) (pullback.fst (π K) (m K i))
private abbrev toK (i : Fin 10) : E K i ⟶ Spec (CommRingCat.of K) :=
  pullback.snd (π K) (m K i)

abbrev originalGammaPairCoordinate (b : Bool) : K×K →+* K :=
  if b then RingHom.snd K K else RingHom.fst K K

abbrev originalWholeOldExceptionalGammaPairPoint (i : Fin 10) (b : Bool) :
    Spec (CommRingCat.of K) ⟶ E K i :=
  Spec.map (CommRingCat.ofHom (originalGammaPairCoordinate K b)) ≫
    (originalCobleStrictTransformExceptionalIntersectionIso K (idx i)).hom ≫ toE K i

theorem originalWholeOldExceptionalGammaPairPoint_over_K (i : Fin 10) (b : Bool) :
    originalWholeOldExceptionalGammaPairPoint K i b ≫ toK K i = 𝟙 _ := by
  let a := CommRingCat.ofHom (originalAMarkedFibreDiagonal K)
  let r := CommRingCat.ofHom (originalGammaPairCoordinate K b)
  have h : a ≫ r = 𝟙 _ := by cases b <;> rfl
  change (Spec.map r ≫ (originalCobleStrictTransformExceptionalIntersectionIso K (idx i)).hom ≫ toE K i) ≫ toK K i = _
  calc
    _ = Spec.map r ≫ ((originalCobleStrictTransformExceptionalIntersectionIso K (idx i)).hom ≫
        originalGammaOldExceptionalIntersectionToK K (idx i)) := by simp only [Category.assoc]
    _ = Spec.map r ≫ Spec.map a :=
      congrArg (fun z => Spec.map r ≫ z) (actual_Gamma_old_exceptional_intersection_iso_over_K K (idx i))
    _ = Spec.map (a ≫ r) := (Spec.map_comp a r).symm
    _ = _ := (congrArg Spec.map h).trans (Spec.map_id _)

theorem original_whole_old_Ei_regular_function_same_scalar_on_actual_Gamma_pair
    (i : Fin 10) (s : Γ(E K i,⊤)) :
    (originalOldFibreSpecCoefficient (originalWholeOldExceptionalGammaPairPoint K i false)).hom s =
    (originalOldFibreSpecCoefficient (originalWholeOldExceptionalGammaPairPoint K i true)).hom s := by
  obtain ⟨C⟩ := originalActualOldMarkedFibrePolynomialCover K i
  let e := originalCobleOldExceptionalLeftFibreIso K i
  let v : Γ(OldMarkedFibre₁ K i,⊤) := e.hom.appTop s
  let a := fun b : Bool => originalWholeOldExceptionalGammaPairPoint K i b
  let l := fun b : Bool => a b ≫ e.inv
  have he : e.inv ≫ OldMarkedFibre₁_toK K i = toK K i := by
    apply (cancel_epi e.hom).mp
    rw [e.hom_inv_id_assoc]
    exact (originalCobleOldExceptionalLeftFibreIso_over_both K i).2.symm
  have hk (b : Bool) : l b ≫ OldMarkedFibre₁_toK K i = 𝟙 _ :=
    (Category.assoc _ _ _).trans ((congrArg (fun z => a b ≫ z) he).trans
      (originalWholeOldExceptionalGammaPairPoint_over_K K i b))
  have hl (b : Bool) : l b ≫ e.hom = a b := by
    change (a b ≫ e.inv) ≫ e.hom = a b
    rw [Category.assoc,e.inv_hom_id,Category.comp_id]
  have hv (b : Bool) : (originalOldFibreSpecCoefficient (a b)).hom s =
      (originalOldFibreSpecCoefficient (l b)).hom v := by
    rw [← hl b]
    change ((l b ≫ e.hom).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom s = _
    (rw [Scheme.Hom.comp_appTop]; rfl)
  obtain ⟨k,hk'⟩ := original_old_Ei_global_functions_same_scalar_at_all_actual_Kpoints K i C v
  exact (hv false).trans ((hk' (l false) (hk false)).trans
    (((hk' (l true) (hk true)).symm).trans (hv true).symm))

end EPIPaperISexticProj.E0AlgebraicSpecialization
