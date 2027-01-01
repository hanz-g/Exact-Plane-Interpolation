import EPIPaperIActualOriginalMarkedSexticTwistGlobalMap
import EPIActualPositiveAdjointChartFrames
import EPIActualNativeFramedIsoDescent

/-! The original Marked.point e homogeneous degree-six map pulls the literal old hyperplane back to O(6d) on the actual
binary Proj. Local native mates are isomorphisms
and the real open cover makes the same global adjoint invertible. -/
noncomputable section
namespace EPI.Incidence.Coble.FirstNormalNativeLine
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open EPI.Incidence.Marked hiding X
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

variable (K : Type u) [Field K] [CharZero K] (e : FieldOfDefinition →+* K)

abbrev markedSexticNativeTwistArrow (d : ℕ) :
    (Scheme.Modules.pullback (actualOriginalMarkedSexticToPlane K e)).obj (markedTargetTwist K d) ⟶
      markedBinaryTwist K d :=
  ((pullbackPushforwardAdjunction (actualOriginalMarkedSexticToPlane K e)).homEquiv
    (markedTargetTwist K d) (markedBinaryTwist K d)).symm (markedSexticTwistGlobalMap K e d)

omit [CharZero K] in
private theorem markedSourceWeightSectionIso (d : ℕ) (i : Fin 3)
    (V : (Proj (markedBinaryGrade K)).Opens) (hV : V ≤ markedSexticSourceOpen K e i) :
    Nonempty ((SheafOfModules.unit V.toScheme.ringCatSheaf : V.toScheme.Modules) ≅
      (markedBinaryTwist K d).restrict V.ι) := by
  let f := markedSexticForm K e i
  have hF : V ≤ Proj.basicOpen (markedBinaryGrade K) (f^d) :=
    fun x hx hn => hV hx (x.isPrime.mem_of_pow_mem d hn)
  exact ⟨frameIso (markedBinaryTwist K d) V (markedOriginalSexticSourcePowerFrame K e i d V)
    (homogeneousBasisEverySubopen (markedBinaryGrade K) (f^d) (homogeneousPower_degree (markedBinaryGrade K) (markedSexticForm_grade K e i) d) V hF)⟩

theorem markedSexticNativeTwistArrow_isIso (d : ℕ) :
    IsIso (markedSexticNativeTwistArrow K e d) := by
  let ν := actualOriginalMarkedSexticToPlane K e
  let U := markedTargetPlaneOpen K
  let W (i : Fin 3) := ν ⁻¹ᵁ U i
  have hW : (⨆ i, W i) = ⊤ :=
    (Scheme.Hom.preimage_iSup ν U).symm.trans
      ((congrArg (fun V : (Proj (markedTargetPlaneGrade K)).Opens => ν ⁻¹ᵁ V) (markedTargetPlaneChartCover K)).trans
        (Scheme.Hom.preimage_top ν))
  apply actual_native_isIso_of_cofinal_framed_restrictions
  intro B x
  have hx : x.val ∈ ⨆ i, W i := hW.ge (Opens.mem_top _)
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
  let V := B ⊓ W i
  have hV : V ≤ ν ⁻¹ᵁ U i := inf_le_right
  have hVS : V ≤ markedSexticSourceOpen K e i := hV.trans (actual_original_marked_sextic_to_plane_full_preimage K e i).le
  let s := markedTargetCoordinateFrame K i d ⊤
  let t := markedOriginalSexticSourcePowerFrame K e i d ⊤
  have hIn : IsIso ((restrictFunctor (U i).ι).map ((markedTargetTwist K d).unitHomEquivTop.symm s)) := by
    let f : MvPolynomial (Fin 3) K := (MvPolynomial.X i)^d
    have hf : f ∈ markedTargetPlaneGrade K d := by
      simpa only [Nat.one_mul] using homogeneousPower_degree (markedTargetPlaneGrade K) (EPI.Incidence.Coble.ProjCoordinates.lin K i) d
    exact restrictGlobalHomogeneousUnit_isIso (markedTargetPlaneGrade K) f hf (U i)
      (fun x hx hn => hx (x.isPrime.mem_of_pow_mem d hn))
  have hOut : IsIso ((restrictFunctor V.ι).map ((markedBinaryTwist K d).unitHomEquivTop.symm t)) :=
    restrictGlobalHomogeneousUnit_isIso (markedBinaryGrade K) ((markedSexticForm K e i)^d)
      (homogeneousPower_degree (markedBinaryGrade K) (markedSexticForm_grade K e i) d) V
      (fun x hx hn => hVS hx (x.isPrime.mem_of_pow_mem d hn))
  exact ⟨V,homOfLE inf_le_left,⟨x.property,hi⟩,
    actual_native_adjoint_isIso_on_framed_smaller_open ν (markedSexticTwistGlobalMap K e d) s t
      (markedSexticTwistGlobalMap_on_global_coordinate K e i d) (U i) V hV hIn hOut,
    markedSourceWeightSectionIso K e d i V hVS⟩

def markedSexticNativeTwistIso (d : ℕ) :
    (Scheme.Modules.pullback (actualOriginalMarkedSexticToPlane K e)).obj (markedTargetTwist K d) ≅
      markedBinaryTwist K d :=
  let _ : IsIso (markedSexticNativeTwistArrow K e d) := markedSexticNativeTwistArrow_isIso K e d
  asIso (markedSexticNativeTwistArrow K e d)


end EPI.Incidence.Coble.FirstNormalNativeLine
