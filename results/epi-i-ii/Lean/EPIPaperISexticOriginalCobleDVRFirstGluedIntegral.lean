import EPIPaperISexticOriginalCobleDVRFirstTwoArmCover
import EPIPaperISexticOriginalCobleDVRNativeFirstOverlapNonempty

/-! The very same first DVR scheme is integral: both actual arms are
integral, their common open is nonempty and dense in the right arm,
and the original left image is thus dense in the glued space.
This is the domain provider for the second blowup over every old point. -/
noncomputable section

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

theorem originalCobleDVRFirstGlued_isIntegral :
    IsIntegral (originalCobleDVRFirstGlued K v) := by
  let Y := originalCobleDVRFirstGlued K v
  let L := originalCobleDVRNativeLeftArm K v
  let P := originalCobleDVRPlane K
  let O : P.Opens := (originalCobleDVRProjectiveCenter K v).support.compl
  let R := O.toScheme
  let H := (originalCobleDVRNativeReesOverlap K v).toScheme
  let b : H ⟶ L := (originalCobleDVRNativeReesOverlap K v).ι
  let c : H ⟶ R := originalCobleDVRNativeOverlapRight K v
  let l : L ⟶ Y := originalCobleDVRFirstLeft K v
  let r : R ⟶ Y := originalCobleDVRFirstRight K v
  obtain ⟨z⟩ := originalCobleDVRNativeReesOverlap_nonempty K v
  let _ : Nonempty L := ⟨b z⟩
  let _ : Nonempty R := ⟨c z⟩
  let _ : Nonempty P := ⟨O.ι (c z)⟩
  let _ : IsIntegral L := BiranII.nonempty_integral_proj
    (reesAlgebra.grade (center (originalCobleDVRMarkedArc K v)))
  let _ : IsIntegral P := BiranII.nonempty_integral_proj (originalCobleDVRPlaneGrading K)
  let _ : IsIntegral R := isIntegral_of_isOpenImmersion O.ι
  let _ : IsOpenImmersion l :=
    MorphismProperty.of_isPullback (originalCobleDVRFirstLeft_cartesian K v)
      (originalCobleDVRPlaneParameterization_isOpenImmersion K)
  let D := originalCobleDVRNativeFirstData K v
  have hw₀ : b ≫ l = colimit.ι D.functor WalkingSpan.zero :=
    colimit.w D.functor WalkingSpan.Hom.fst
  have hw₁ : c ≫ r = colimit.ι D.functor WalkingSpan.zero :=
    colimit.w D.functor WalkingSpan.Hom.snd
  have hn : l (b z) = r (c z) :=
    (Scheme.Hom.comp_apply b l z).symm.trans
      ((congrArg (fun f : H ⟶ Y => f z) (hw₀.trans hw₁.symm)).trans
        (Scheme.Hom.comp_apply c r z))
  let V : R.Opens := r ⁻¹ᵁ l.opensRange
  have hz : c z ∈ V := Scheme.Hom.mem_opensRange.mpr ⟨b z,hn⟩
  have hD : Dense (V : Set R) := V.isOpen.dense ⟨c z,hz⟩
  have hV : (V : Set R) ⊆ r ⁻¹' closure (Set.range l) := by
    intro x hx
    have hxr : r x ∈ l.opensRange := hx
    exact subset_closure (Scheme.Hom.mem_opensRange.mp hxr)
  have hR : Set.range r ⊆ closure (Set.range l) := by
    rintro y ⟨x,rfl⟩
    have hx : x ∈ closure (V : Set R) := hD.closure_eq.symm ▸ Set.mem_univ x
    exact closure_minimal hV (isClosed_closure.preimage r.continuous) hx
  let C := originalCobleDVRFirstTwoArmCover K v
  have hC : closure (Set.range l) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨i,x,hx⟩ := C.exists_eq y
    change Bool at i
    cases i
    · exact subset_closure ⟨x,hx⟩
    · exact hR ⟨x,hx⟩
  have hI : IsIrreducible (Set.univ : Set Y) := by
    have hm : IsIrreducible (Set.range l) := by
      simpa only [Set.image_univ] using (IrreducibleSpace.isIrreducible_univ L).image
        (fun x : L => l x) l.continuous.continuousOn
    exact hC ▸ hm.closure
  let _ : IrreducibleSpace Y :=
    { isPreirreducible_univ := hI.isPreirreducible, toNonempty := ⟨l (b z)⟩ }
  let _ : ∀ i : C.I₀, IsReduced (C.X i) := by
    intro i
    change Bool at i
    cases i
    · exact inferInstanceAs (IsReduced L)
    · exact inferInstanceAs (IsReduced R)
  let _ : IsReduced Y := IsReduced.of_openCover Y C
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

theorem originalCobleDVRFirst_nonempty_affine_sections_domain
    (U : (originalCobleDVRFirstGlued K v).affineOpens) (x : originalCobleDVRFirstGlued K v)
    (hx : x ∈ U.val) : IsDomain Γ(originalCobleDVRFirstGlued K v,U.val) := by
  let _ : IsIntegral (originalCobleDVRFirstGlued K v) := originalCobleDVRFirstGlued_isIntegral K v
  let _ : Nonempty U.val := ⟨⟨x,hx⟩⟩
  infer_instance

end EPIPaperISexticProj.E0AlgebraicSpecialization
