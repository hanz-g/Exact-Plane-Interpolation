import EPIPaperISexticOriginalCoblePuncturedIdealScalars
import EPIPaperIOriginalNativeOffOpenUnit

/-! The actual native adjunction unit identifies original module
sections on the two actual images of each punctured subopen, with
exact scalar action through the same π.appLE. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.OriginalNativeOffOpenUnit
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalCobleOldPuncturedToPlane_isOpenImmersion

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev originalCoblePuncturedPlaneImage (A : (originalCobleOldPuncturedOpen K).toScheme.Opens) :
    (originalPlane K).Opens :=
  originalCobleOldPuncturedToPlane K ''ᵁ A

abbrev originalCoblePuncturedOldImage (A : (originalCobleOldPuncturedOpen K).toScheme.Opens) :
    (OriginalCobleGluedOldArm K).Opens :=
  originalCobleOldPuncturedLeg K ''ᵁ A

theorem originalCoblePuncturedPlaneImage_le_puncture
    (A : (originalCobleOldPuncturedOpen K).toScheme.Opens) :
    originalCoblePuncturedPlaneImage K A ≤ originalCobleMarkedPlaneComplement K := by
  let U := originalCobleMarkedPlaneComplement K
  let e := originalCobleGluedOldComplementIso K
  let π := originalCobleGluedOldProjection K
  let g := originalCobleOldPuncturedToPlane K
  let _ : IsOpenImmersion g := originalCobleOldPuncturedToPlane_isOpenImmersion K
  have h : e.hom ≫ U.ι = g :=
    (congrArg (fun f => f ≫ U.ι) (originalCobleGluedOldComplementIso_hom K)).trans
      (morphismRestrict_ι π U)
  have hActual : g.opensRange = (e.hom ≫ U.ι).opensRange := by
    apply Opens.ext
    change Set.range g = Set.range (e.hom ≫ U.ι)
    rw [h]
  have hRange : g.opensRange = U :=
    hActual.trans ((Scheme.Hom.opensRange_comp_of_isIso e.hom U.ι).trans U.opensRange_ι)
  exact (g.image_mono (show A ≤ ⊤ from le_top)).trans
    ((g.image_top_eq_opensRange.trans hRange).le)

theorem originalCoblePuncturedOldImage_eq_preimage
    (A : (originalCobleOldPuncturedOpen K).toScheme.Opens) :
    originalCoblePuncturedOldImage K A =
      (originalCobleGluedOldProjection K) ⁻¹ᵁ originalCoblePuncturedPlaneImage K A := by
  let π := originalCobleGluedOldProjection K
  let g := originalCobleOldPuncturedToPlane K
  let _ : IsOpenImmersion g := originalCobleOldPuncturedToPlane_isOpenImmersion K
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,rfl⟩
  · intro x hx
    have hp : π x ∈ originalCoblePuncturedPlaneImage K A := hx
    let z : (originalCobleOldPuncturedOpen K).toScheme :=
      ⟨x, originalCoblePuncturedPlaneImage_le_puncture K A hp⟩
    obtain ⟨y,hy,he⟩ := hp
    have hz : g y = g z := he
    have heq := g.isOpenEmbedding.injective hz
    exact ⟨z,heq ▸ hy,rfl⟩

/-- The native pullback-unit section map, followed only by restriction
through the actual equality of image opens. -/
def originalCoblePuncturedModulePull (M : (originalPlane K).Modules)
    (A : (originalCobleOldPuncturedOpen K).toScheme.Opens) :
    Γ(M, originalCoblePuncturedPlaneImage K A) →
      Γ((pullback (originalCobleGluedOldProjection K)).obj M, originalCoblePuncturedOldImage K A) :=
  let π := originalCobleGluedOldProjection K
  let U := originalCoblePuncturedPlaneImage K A
  let e := homOfLE (originalCoblePuncturedOldImage_eq_preimage K A).le
  fun s => ((pullback π).obj M).presheaf.map e.op
    (((pullbackPushforwardAdjunction π).unit.app M).app U s)

theorem originalCoblePuncturedModulePull_bijective (M : (originalPlane K).Modules)
    (A : (originalCobleOldPuncturedOpen K).toScheme.Opens) :
    Function.Bijective (originalCoblePuncturedModulePull K M A) := by
  let π := originalCobleGluedOldProjection K
  let V := originalCobleMarkedPlaneComplement K
  let U := originalCoblePuncturedPlaneImage K A
  let h := originalCoblePuncturedOldImage_eq_preimage K A
  let L := (pullback π).obj M
  let R := L.presheaf.map (homOfLE h.le).op
  have hOff : IsIso (π.resLE V (π ⁻¹ᵁ V) le_rfl) := by
    rw [π.resLE_eq_morphismRestrict]
    exact originalCobleGluedOldProjection_restrict_isIso K
  have hη := native_pullback_unit_app_bijective_on_isomorphic_open π V hOff M U
    (originalCoblePuncturedPlaneImage_le_puncture K A)
  have hE : homOfLE h.le = eqToHom h := Subsingleton.elim _ _
  let _ : IsIso R :=
    (congrArg (fun f : originalCoblePuncturedOldImage K A ⟶ π ⁻¹ᵁ U =>
      IsIso (L.presheaf.map f.op)) hE).mpr inferInstance
  exact (ConcreteCategory.bijective_of_isIso R).comp hη

theorem originalCoblePuncturedModulePull_smul (M : (originalPlane K).Modules)
    (A : (originalCobleOldPuncturedOpen K).toScheme.Opens)
    (a : Γ(originalPlane K, originalCoblePuncturedPlaneImage K A))
    (s : Γ(M, originalCoblePuncturedPlaneImage K A)) :
    originalCoblePuncturedModulePull K M A (a • s) =
      (originalCobleOldPuncturedSectionPull K A).hom a • originalCoblePuncturedModulePull K M A s := by
  let π := originalCobleGluedOldProjection K
  let U := originalCoblePuncturedPlaneImage K A
  let V := originalCoblePuncturedOldImage K A
  let h := originalCoblePuncturedOldImage_eq_preimage K A
  let L := (pullback π).obj M
  let u := (pullbackPushforwardAdjunction π).unit.app M
  let e : V ⟶ π ⁻¹ᵁ U := homOfLE h.le
  have hs : (show Γ(L, π ⁻¹ᵁ U) from u.app U (a • s)) =
      (π.app U).hom a • (show Γ(L, π ⁻¹ᵁ U) from u.app U s) := u.app_smul a s
  have hscalar : ((OriginalCobleGluedOldArm K).presheaf.map e.op).hom ((π.app U).hom a) =
      (originalCobleOldPuncturedSectionPull K A).hom a := rfl
  have hrestrict :
      L.presheaf.map e.op ((π.app U).hom a • (show Γ(L, π ⁻¹ᵁ U) from u.app U s)) =
      ((OriginalCobleGluedOldArm K).presheaf.map e.op).hom ((π.app U).hom a) •
        L.presheaf.map e.op (show Γ(L, π ⁻¹ᵁ U) from u.app U s) :=
    L.val.map_smul e.op ((π.app U).hom a) (u.app U s)
  rw [hscalar] at hrestrict
  exact (congrArg (L.presheaf.map e.op).hom hs).trans hrestrict

end EPIPaperISexticProj.E0AlgebraicSpecialization
