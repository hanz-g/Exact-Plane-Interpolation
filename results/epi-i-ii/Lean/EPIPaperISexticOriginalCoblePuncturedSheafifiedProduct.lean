import EPIPaperISexticOriginalCoblePuncturedProductTransport

/-! Descend a section of the *sheafified* original strict-transform
product to the *sheafified* original plane product via the actual
punctured projection. The raw comparison is used on an affine
refinement of the original sheafification sieve. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.SchemeActualIdealTimesModule
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev originalCoblePlanePunctureUnit (M : (originalPlane K).Modules) :=
  ((pullbackPushforwardAdjunction (originalCobleGluedOldProjection K)).unit.app M).app
    (originalCobleMarkedPlaneComplement K)

private theorem module_open_restrict_comp {Y : Scheme.{u}} (M : Y.Modules)
    {U V W : Y.Opens} (i : V ⟶ U) (j : W ⟶ V) (k : W ⟶ U) (s : Γ(M,U)) :
    M.presheaf.map j.op (M.presheaf.map i.op s) = M.presheaf.map k.op s := by
  have h : M.presheaf.map (j ≫ i).op s =
      M.presheaf.map j.op (M.presheaf.map i.op s) := by rw [op_comp, Functor.map_comp_apply]
  exact h.symm.trans
    (congrArg (fun f : W ⟶ U => M.presheaf.map f.op s) (Subsingleton.elim _ _))

/-- Ambient image comparison on both sides is natural for the actual
unit evaluated on the full original puncture. -/
theorem originalCoblePuncturedModulePull_restriction (M : (originalPlane K).Modules)
    (A : (originalCobleOldPuncturedOpen K).toScheme.Opens)
    (s : Γ(M, originalCobleMarkedPlaneComplement K)) :
    originalCoblePuncturedModulePull K M A
      (M.presheaf.map (homOfLE (originalCoblePuncturedPlaneImage_le_puncture K A)).op s) =
    ((pullback (originalCobleGluedOldProjection K)).obj M).presheaf.map
      (homOfLE ((originalCobleOldPuncturedOpen K).ι_image_le A)).op
      (originalCoblePlanePunctureUnit K M s) := by
  let U := originalCobleMarkedPlaneComplement K
  let π := originalCobleGluedOldProjection K
  let L := (pullback π).obj M
  let u := (pullbackPushforwardAdjunction π).unit.app M
  let B := originalCoblePuncturedPlaneImage K A
  let D := originalCoblePuncturedOldImage K A
  let f : B ⟶ U := homOfLE (originalCoblePuncturedPlaneImage_le_puncture K A)
  let g : (π ⁻¹ᵁ B) ⟶ (π ⁻¹ᵁ U) := (Opens.map π.base).map f
  let e : D ⟶ π ⁻¹ᵁ B := homOfLE (originalCoblePuncturedOldImage_eq_preimage K A).le
  let k : D ⟶ π ⁻¹ᵁ U := homOfLE ((originalCobleOldPuncturedOpen K).ι_image_le A)
  have h : (show Γ(L,π ⁻¹ᵁ B) from u.app B (M.presheaf.map f.op s)) =
    L.presheaf.map g.op (show Γ(L,π ⁻¹ᵁ U) from u.app U s) :=
    u.mapPresheaf.naturality_apply f.op s
  exact (congrArg (L.presheaf.map e.op).hom h).trans (module_open_restrict_comp L g e k (u.app U s))

private theorem lift_plane_puncture_point (x : originalPlane K)
    (hx : x ∈ originalCobleMarkedPlaneComplement K) :
    ∃ y : (originalCobleOldPuncturedOpen K).toScheme, originalCobleOldPuncturedToPlane K y = x := by
  let U := originalCobleMarkedPlaneComplement K
  let π := originalCobleGluedOldProjection K
  let e := originalCobleGluedOldComplementIso K
  let xU : U.toScheme := ⟨x,hx⟩
  let y := e.inv xU
  have he : e.hom ≫ U.ι = originalCobleOldPuncturedToPlane K :=
    (congrArg (fun f => f ≫ U.ι) (originalCobleGluedOldComplementIso_hom K)).trans
      (morphismRestrict_ι π U)
  have h₀ : e.hom y = xU :=
    congrArg (fun f : U.toScheme ⟶ U.toScheme => f xU) e.inv_hom_id
  refine ⟨y, ?_⟩
  exact (congrArg (fun f : (originalCobleOldPuncturedOpen K).toScheme ⟶ originalPlane K => f y)
    he.symm).trans (congrArg U.ι h₀)

/-- A native plane section whose pullback lies in the actual old
sheafified product belongs to the actual plane sheafified product. -/
theorem originalCoblePlanePunctureUnit_reflects_product
    (M : (originalPlane K).Modules) (s : Γ(M, originalCobleMarkedPlaneComplement K))
    (hs : originalCoblePlanePunctureUnit K M s ∈
      (idealTimesModule (originalCobleStrictTransformIdeal K)
        ((pullback (originalCobleGluedOldProjection K)).obj M)).toSubmodule.obj
        (op (originalCobleOldPuncturedOpen K))) :
    s ∈ (idealTimesModule (literalSexticOriginalQuotientToPlane K).ker M).toSubmodule.obj
      (op (originalCobleMarkedPlaneComplement K)) := by
  let U := originalCobleMarkedPlaneComplement K
  let Y := OriginalCobleGluedOldArm K
  let V := originalCobleOldPuncturedOpen K
  let π := originalCobleGluedOldProjection K
  let L := (pullback π).obj M
  let j := V.ι
  let g := originalCobleOldPuncturedToPlane K
  let Cs := sectionProductPresheaf (literalSexticOriginalQuotientToPlane K).ker M
  let Ds := sectionProductPresheaf (originalCobleStrictTransformIdeal K) L
  let z : Γ(L,V) := originalCoblePlanePunctureUnit K M s
  obtain ⟨S,hS,hRaw⟩ := Ds.mem_sheafify_iff.mp hs
  let T := Cs.toSubfunctor.sieveOfSection s
  refine Cs.mem_sheafify_iff.mpr ⟨T,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy⟩ := lift_plane_puncture_point K x hx
    obtain ⟨W,f,hf,hyW⟩ := hS y.val y.property
    have hpre : y ∈ j ⁻¹ᵁ W := hyW
    obtain ⟨_,⟨A,hA,rfl⟩,hyA,hAW⟩ :=
      V.toScheme.isBasis_affineOpens.exists_subset_of_mem_open hpre (j ⁻¹ᵁ W).is_open'
    let A' : V.toScheme.affineOpens := ⟨A,hA⟩
    let B := originalCoblePuncturedPlaneImage K A
    let D := originalCoblePuncturedOldImage K A
    let e : D ⟶ W := homOfLE ((j.image_mono hAW).trans (j.image_preimage_le W))
    let k : B ⟶ U := homOfLE (originalCoblePuncturedPlaneImage_le_puncture K A)
    have hD : L.presheaf.map (e ≫ f).op z ∈ Ds.obj (op D) :=
      hRaw (e ≫ f) (S.downward_closed hf e)
    obtain ⟨v,hv,hval⟩ := originalCoblePuncturedModulePull_raw_preimage K M A'
      (L.presheaf.map (e ≫ f).op z) hD
    have hNat : originalCoblePuncturedModulePull K M A (M.presheaf.map k.op s) =
      L.presheaf.map (e ≫ f).op z := by
      have h := originalCoblePuncturedModulePull_restriction K M A s
      have hmap : homOfLE (V.ι_image_le A) = e ≫ f := Subsingleton.elim _ _
      exact h.trans (congrArg (fun r : D ⟶ V => L.presheaf.map r.op z) hmap)
    have hEq : v = M.presheaf.map k.op s :=
      (originalCoblePuncturedModulePull_bijective K M A).1 (hval.trans hNat.symm)
    have hB : M.presheaf.map k.op s ∈ Cs.obj (op B) := hEq ▸ hv
    have hk : T k := (PresheafOfModules.Submodule.toSubfunctor_sieveOfSection_apply Cs s k).2 hB
    exact ⟨B,k,hk,⟨y,hyA,hy⟩⟩
  · intro W f hf
    exact (PresheafOfModules.Submodule.toSubfunctor_sieveOfSection_apply Cs s f).1 hf

end EPIPaperISexticProj.E0AlgebraicSpecialization
