import EPIPaperISexticOriginalCoblePuncturedModulePull
import EPISchemeActualIdealTimesModule
import Mathlib.LinearAlgebra.Span.Basic

/-! The whole raw product span transports through the same native
pullback unit on the actual images of each punctured affine open.
This does not identify raw sections with sheafified sections. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules EPI.SchemeActualIdealTimesModule
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

def originalCoblePuncturedModulePullLinear (M : (originalPlane K).Modules)
    (A : (originalCobleOldPuncturedOpen K).toScheme.Opens) :
    Γ(M, originalCoblePuncturedPlaneImage K A)
      →ₛₗ[(originalCobleOldPuncturedSectionPull K A).hom]
        Γ((pullback (originalCobleGluedOldProjection K)).obj M, originalCoblePuncturedOldImage K A) where
  toFun := originalCoblePuncturedModulePull K M A
  map_add' x y := by
    let π := originalCobleGluedOldProjection K
    let U := originalCoblePuncturedPlaneImage K A
    let V := originalCoblePuncturedOldImage K A
    let L := (pullback π).obj M
    let e : V ⟶ π ⁻¹ᵁ U := homOfLE (originalCoblePuncturedOldImage_eq_preimage K A).le
    let r : Γ(L, π ⁻¹ᵁ U) →+ Γ(L, V) := (L.presheaf.map e.op).hom
    let u : Γ(M, U) →+ Γ(L, π ⁻¹ᵁ U) := (((pullbackPushforwardAdjunction π).unit.app M).app U).hom
    change r (u (x+y)) = r (u x) + r (u y)
    exact (congrArg r (u.map_add x y)).trans (r.map_add (u x) (u y))
  map_smul' := originalCoblePuncturedModulePull_smul K M A

theorem originalCoblePuncturedModulePullLinear_smul (M : (originalPlane K).Modules)
    (A : (originalCobleOldPuncturedOpen K).toScheme.Opens)
    (a : Γ(originalPlane K, originalCoblePuncturedPlaneImage K A))
    (s : Γ(M, originalCoblePuncturedPlaneImage K A)) :
    originalCoblePuncturedModulePullLinear K M A (a • s) =
      (originalCobleOldPuncturedSectionPull K A).hom a • originalCoblePuncturedModulePullLinear K M A s :=
  originalCoblePuncturedModulePull_smul K M A a s

/-- Equality of the actual product-generator sets after native transport. -/
theorem originalCoblePuncturedModulePull_generators (M : (originalPlane K).Modules)
    (A : (originalCobleOldPuncturedOpen K).toScheme.affineOpens) :
    Set.image (originalCoblePuncturedModulePull K M A.val)
      (productGenerators (literalSexticOriginalQuotientToPlane K).ker M
        (originalCoblePuncturedPlaneImage K A.val)) =
      productGenerators (originalCobleStrictTransformIdeal K)
        ((pullback (originalCobleGluedOldProjection K)).obj M) (originalCoblePuncturedOldImage K A.val) := by
  let U := originalCoblePuncturedPlaneImage K A.val
  let V := originalCoblePuncturedOldImage K A.val
  let π := originalCobleGluedOldProjection K
  let L := (pullback π).obj M
  let q := (originalCobleOldPuncturedSectionPull K A.val).hom
  let f := originalCoblePuncturedModulePull K M A.val
  let I := (literalSexticOriginalQuotientToPlane K).ker
  let J := originalCobleStrictTransformIdeal K
  apply Set.ext
  intro z
  constructor
  · rintro ⟨_,⟨a,ha,t,rfl⟩,rfl⟩
    exact ⟨q a, (originalCobleOldPuncturedSectionPull_mem K A a).mp ha, f t,
      (originalCoblePuncturedModulePull_smul K M A.val a t).symm⟩
  · rintro ⟨b,hb,t,rfl⟩
    obtain ⟨a,ha⟩ := (originalCobleOldPuncturedSectionPull_bijective K A.val).2 b
    obtain ⟨x,hx⟩ := (originalCoblePuncturedModulePull_bijective K M A.val).2 t
    have haJ : q a ∈ J.sections V := ha.symm ▸ hb
    have haI : a ∈ I.sections U := (originalCobleOldPuncturedSectionPull_mem K A a).mpr haJ
    refine ⟨a • x,⟨a,haI,x,rfl⟩,?_⟩
    exact (originalCoblePuncturedModulePull_smul K M A.val a x).trans
      (congrArg₂ (fun c : Γ(OriginalCobleGluedOldArm K,V) => fun y : Γ(L,V) => c • y) ha hx)

/-- Every raw product section of the original strict-transform ideal
comes from the raw product of the original plane sextic ideal. -/
theorem originalCoblePuncturedModulePull_raw_preimage (M : (originalPlane K).Modules)
    (A : (originalCobleOldPuncturedOpen K).toScheme.affineOpens)
    (s : Γ((pullback (originalCobleGluedOldProjection K)).obj M, originalCoblePuncturedOldImage K A.val))
    (hs : s ∈ (sectionProductPresheaf (originalCobleStrictTransformIdeal K)
      ((pullback (originalCobleGluedOldProjection K)).obj M)).obj (op (originalCoblePuncturedOldImage K A.val))) :
    ∃ t ∈ (sectionProductPresheaf (literalSexticOriginalQuotientToPlane K).ker M).obj
          (op (originalCoblePuncturedPlaneImage K A.val)),
      originalCoblePuncturedModulePull K M A.val t = s := by
  let U := originalCoblePuncturedPlaneImage K A.val
  let V := originalCoblePuncturedOldImage K A.val
  let L := (pullback (originalCobleGluedOldProjection K)).obj M
  let I := (literalSexticOriginalQuotientToPlane K).ker
  let J := originalCobleStrictTransformIdeal K
  let q := (originalCobleOldPuncturedSectionPull K A.val).hom
  let f := originalCoblePuncturedModulePullLinear K M A.val
  let _ : RingHomSurjective q := ⟨(originalCobleOldPuncturedSectionPull_bijective K A.val).2⟩
  have hMap : (Submodule.span Γ(originalPlane K,U) (productGenerators I M U)).map f =
      Submodule.span Γ(OriginalCobleGluedOldArm K,V) (productGenerators J L V) :=
    (Submodule.map_span f (productGenerators I M U)).trans
      (congrArg (Submodule.span Γ(OriginalCobleGluedOldArm K,V))
        (originalCoblePuncturedModulePull_generators K M A))
  have hm : s ∈ (Submodule.span Γ(originalPlane K,U) (productGenerators I M U)).map f :=
    hMap.symm ▸ hs
  exact Submodule.mem_map.mp hm

end EPIPaperISexticProj.E0AlgebraicSpecialization
