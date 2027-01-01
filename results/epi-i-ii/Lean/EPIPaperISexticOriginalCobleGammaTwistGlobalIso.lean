import EPIPaperISexticOriginalCobleGammaTwistGlobalMap
import EPIActualPositiveAdjointChartFrames
import EPIActualNativeFramedIsoDescent

/-! The literal old hyperplane restricts to O(6d) on the actual
normalized strict transform Γ. Local native mates are isomorphisms
and the real open cover makes the same global adjoint invertible. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ProjHomogeneousSectionFrame EPI.ActualOpenModuleFrame EPI.ActualNativeAdjointFrames
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u v

private theorem homogeneousBasisEverySubopen
    {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (G : ℕ → σ) [GradedRing G] {D : ℕ} (f : A) (hf : f ∈ G D)
    (U : (Proj G).Opens) (hU : U ≤ Proj.basicOpen G f) (T : (Proj G).Opens) (hT : T ≤ U) :
    Function.Bijective (fun r : Γ(Proj G,T) => r •
      (Proj.twistingSheaf G (D : ℤ)).presheaf.map (homOfLE hT).op (homogeneousFrame G f hf U)) := by
  rw [homogeneousFrame_restrict G hf (homOfLE hT)]
  exact (homogeneousFrameLinearEquiv G f hf (hT.trans hU)).bijective

private theorem restrictGlobalHomogeneousUnit_isIso
    {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (G : ℕ → σ) [GradedRing G] {D : ℕ} (f : A) (hf : f ∈ G D)
    (U : (Proj G).Opens) (hU : U ≤ Proj.basicOpen G f) :
    IsIso ((restrictFunctor U.ι).map ((Proj.twistingSheaf G (D : ℤ)).unitHomEquivTop.symm
      (homogeneousFrame G f hf ⊤))) :=
  actual_native_unit_restrict_isIso_of_frame (Proj.twistingSheaf G (D : ℤ)) U
    (homogeneousFrame G f hf ⊤) fun V hV => by
      rw [homogeneousFrame_restrict G hf V.leTop]
      exact (homogeneousFrameLinearEquiv G f hf (hV.trans hU)).bijective

variable (K : Type u) [Field K]

abbrev originalGammaBinaryNativeTwistArrow (d : ℕ) :
    (Scheme.Modules.pullback (literalSexticOriginalToPlane K)).obj (gammaTargetTwist K d) ⟶
      gammaBinaryTwist K d :=
  ((pullbackPushforwardAdjunction (literalSexticOriginalToPlane K)).homEquiv
    (gammaTargetTwist K d) (gammaBinaryTwist K d)).symm (originalGammaTwistGlobalMap K d)

private theorem gammaSourceWeightSectionIso (d : ℕ) (i : Fin 3)
    (V : (Proj (grade K)).Opens) (hV : V ≤ literalGammaSourceOpen K i) :
    Nonempty ((SheafOfModules.unit V.toScheme.ringCatSheaf : V.toScheme.Modules) ≅
      (gammaBinaryTwist K d).restrict V.ι) := by
  let f := forms K i
  have hF : V ≤ Proj.basicOpen (grade K) (f^d) :=
    fun x hx hn => hV hx (x.isPrime.mem_of_pow_mem d hn)
  exact ⟨frameIso (gammaBinaryTwist K d) V (originalCobleSexticSourcePowerFrame K i d V)
    (homogeneousBasisEverySubopen (grade K) (f^d) (homogeneousPower_degree (grade K) (forms_grade K i) d) V hF)⟩

theorem originalGammaBinaryNativeTwistArrow_isIso (d : ℕ) :
    IsIso (originalGammaBinaryNativeTwistArrow K d) := by
  let ν := literalSexticOriginalToPlane K
  let U := literalGammaPlaneOpen K
  let W (i : Fin 3) := ν ⁻¹ᵁ U i
  have hW : (⨆ i, W i) = ⊤ :=
    (Scheme.Hom.preimage_iSup ν U).symm.trans
      ((congrArg (fun V : (Proj (planeGrade K)).Opens => ν ⁻¹ᵁ V) (originalGammaPlaneChartCover K)).trans
        (Scheme.Hom.preimage_top ν))
  apply actual_native_isIso_of_cofinal_framed_restrictions
  intro B x
  have hx : x.val ∈ ⨆ i, W i := hW.ge (Opens.mem_top _)
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
  let V := B ⊓ W i
  have hV : V ≤ ν ⁻¹ᵁ U i := inf_le_right
  have hVS : V ≤ literalGammaSourceOpen K i := hV.trans (literalSexticOriginalToPlane_full_preimage K i).le
  let s := gammaTargetCoordinateFrame K i d ⊤
  let t := originalCobleSexticSourcePowerFrame K i d ⊤
  have hIn : IsIso ((restrictFunctor (U i).ι).map ((gammaTargetTwist K d).unitHomEquivTop.symm s)) := by
    let f := (planeY K i)^d
    have hf : f ∈ planeGrade K d := by
      simpa only [Nat.one_mul] using homogeneousPower_degree (planeGrade K) (planeY_grade K i) d
    exact restrictGlobalHomogeneousUnit_isIso (planeGrade K) f hf (U i)
      (fun x hx hn => hx (x.isPrime.mem_of_pow_mem d hn))
  have hOut : IsIso ((restrictFunctor V.ι).map ((gammaBinaryTwist K d).unitHomEquivTop.symm t)) :=
    restrictGlobalHomogeneousUnit_isIso (grade K) ((forms K i)^d)
      (homogeneousPower_degree (grade K) (forms_grade K i) d) V
      (fun x hx hn => hVS hx (x.isPrime.mem_of_pow_mem d hn))
  exact ⟨V,homOfLE inf_le_left,⟨x.property,hi⟩,
    actual_native_adjoint_isIso_on_framed_smaller_open ν (originalGammaTwistGlobalMap K d) s t
      (originalGammaTwistGlobalMap_on_global_coordinate K i d) (U i) V hV hIn hOut,
    gammaSourceWeightSectionIso K d i V hVS⟩

def originalGammaBinaryNativeTwistIso (d : ℕ) :
    (Scheme.Modules.pullback (literalSexticOriginalToPlane K)).obj (gammaTargetTwist K d) ≅
      gammaBinaryTwist K d :=
  let _ : IsIso (originalGammaBinaryNativeTwistArrow K d) := originalGammaBinaryNativeTwistArrow_isIso K d
  asIso (originalGammaBinaryNativeTwistArrow K d)

variable [CharZero K] [IsAlgClosed K]

/-- The actual Γ→old surface→plane pulls O(d) back to O(6d) transported
along the actual proved binary normalization isomorphism of Γ. -/
def originalCobleGammaOldHyperplaneTwistIso (d : ℕ) :
    (Scheme.Modules.pullback (originalCobleGammaOldPlane K)).obj (gammaTargetTwist K d) ≅
      (Scheme.Modules.pullback (originalCobleStrictTransformIsoSource K).hom).obj (gammaBinaryTwist K d) :=
  let e := (originalCobleStrictTransformIsoSource K).hom
  let ν := literalSexticOriginalToPlane K
  let L := gammaTargetTwist K d
  (pullbackCongr (original_Coble_Gamma_old_plane_via_actual_binary_source K).symm).app L ≪≫
    (pullbackComp e ν).symm.app L ≪≫
      (Scheme.Modules.pullback e).mapIso (originalGammaBinaryNativeTwistIso K d)

end EPIPaperISexticProj.E0AlgebraicSpecialization
