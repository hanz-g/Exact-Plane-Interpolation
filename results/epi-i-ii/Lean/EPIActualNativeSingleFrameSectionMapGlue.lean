import EPISchemeNativeCoverFrameCocycleIso

/-! A thin arbitrary-target adaptation of the strict native frame map
gluer: the source is a line with genuine scalar bases on a real cover;
the target sections need not each be a basis. This is required for
the two actual summand maps O_Gamma(2) → i^*I, whose target is rank two.
No geometry or substitute module is introduced. -/
noncomputable section
namespace EPI.ActualNativeSingleFrameSectionMapGlue
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.SchemeNativeCoverFrameCocycle EPI.SchemeNativeModuleOverlapMapGluing
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {X : Scheme.{u}} {ι : Type u} {C : ι → X.Opens} {M N : X.Modules}
variable (F : NativeCoverFrames C M) (t : ∀ i, Γ(N,C i))

abbrev targetOn (i : ι) (U : X.Opens) (hU : U≤C i) : Γ(N,U) :=
  N.presheaf.map (homOfLE hU).op (t i)

abbrev SameNativeSectionTransitions : Prop :=
  ∀ i j, ∃ r : Γ(X,C i⊓C j),
    F.on j (C i⊓C j) inf_le_right = r • F.on i (C i⊓C j) inf_le_left ∧
    targetOn t j (C i⊓C j) inf_le_right = r • targetOn t i (C i⊓C j) inf_le_left

private theorem target_restrict_on (i : ι) {V U : X.Opens}
    (j : V⟶U) (hV : V≤C i) (hU : U≤C i) :
    N.presheaf.map j.op (targetOn t i U hU)=targetOn t i V hV := by
  have hh : j≫homOfLE hU=homOfLE hV := Subsingleton.elim _ _
  exact (ConcreteCategory.congr_hom (N.presheaf.map_comp (homOfLE hU).op j.op) (t i)).symm.trans
    (congrArg (fun k : V⟶C i => N.presheaf.map k.op (t i)) hh)

def localFrameSectionMap (i : ι) (U : X.Opens) (hU : U≤C i) :
    Γ(M,U) →ₗ[Γ(X,U)] Γ(N,U) :=
  (LinearMap.toSpanSingleton _ _ (targetOn t i U hU)).comp
    (F.linearEquiv i U hU).symm.toLinearMap

theorem localFrameSectionMap_on_scalar (i : ι) (U : X.Opens) (hU : U≤C i)
    (r : Γ(X,U)) :
    localFrameSectionMap F t i U hU (r • F.on i U hU)=r • targetOn t i U hU := by
  let b := F.linearEquiv i U hU
  let d := LinearMap.toSpanSingleton (Γ(X,U)) (Γ(N,U)) (targetOn t i U hU)
  change d (b.symm (b r))=d r
  exact congrArg d (b.symm_apply_apply r)

private theorem localFrameSectionMap_restrict (i : ι) {V U : X.Opens}
    (j : V⟶U) (hV : V≤C i) (hU : U≤C i) (s : Γ(M,U)) :
    localFrameSectionMap F t i V hV (M.presheaf.map j.op s)=
      N.presheaf.map j.op (localFrameSectionMap F t i U hU s) := by
  let b := F.linearEquiv i U hU
  let a := b.symm s
  have hs : s=a • F.on i U hU := (b.apply_symm_apply s).symm
  rw [hs,Scheme.Modules.map_smul M,F.restrict_on i j hV hU,
    localFrameSectionMap_on_scalar,localFrameSectionMap_on_scalar,Scheme.Modules.map_smul N,
    target_restrict_on t i j hV hU]

private theorem localFrameSectionMap_agree (H : SameNativeSectionTransitions F t)
    (i j : ι) (V : X.Opens) (hi : V≤C i) (hj : V≤C j) (s : Γ(M,V)) :
    localFrameSectionMap F t i V hi s=localFrameSectionMap F t j V hj s := by
  let U := C i⊓C j
  let k : V⟶U := homOfLE (le_inf hi hj)
  obtain ⟨r,hF,ht⟩ := H i j
  let a : Γ(X,V) := X.presheaf.map k.op r
  have hF' : F.on j V hj=a • F.on i V hi := by
    have hh := congrArg (M.presheaf.map k.op).hom hF
    rw [F.restrict_on j k hj inf_le_right,Scheme.Modules.map_smul M,
      F.restrict_on i k hi inf_le_left] at hh
    exact hh
  have ht' : targetOn t j V hj=a • targetOn t i V hi := by
    have hh := congrArg (N.presheaf.map k.op).hom ht
    rw [target_restrict_on t j k hj inf_le_right,Scheme.Modules.map_smul N,
      target_restrict_on t i k hi inf_le_left] at hh
    exact hh
  let b := F.linearEquiv j V hj
  let z := b.symm s
  have hs : s=z • F.on j V hj := (b.apply_symm_apply s).symm
  have hs' : s=(z*a) • F.on i V hi :=
    hs.trans ((congrArg (z • ·) hF').trans (mul_smul z a (F.on i V hi)).symm)
  have hT : (z*a) • targetOn t i V hi=z • targetOn t j V hj :=
    (mul_smul z a (targetOn t i V hi)).trans (congrArg (z • ·) ht').symm
  exact (congrArg (localFrameSectionMap F t i V hi) hs').trans
    ((localFrameSectionMap_on_scalar F t i V hi (z*a)).trans
      (hT.trans ((localFrameSectionMap_on_scalar F t j V hj z).symm.trans
        (congrArg (localFrameSectionMap F t j V hj) hs).symm)))

def compatibleFrameSectionMap (H : SameNativeSectionTransitions F t) :
    CompatibleLinearMaps C M N where
  on := localFrameSectionMap F t
  restrict := by
    intro i V U j hV hU s
    exact localFrameSectionMap_restrict F t i j hV hU s
  agree i j V hi hj s := localFrameSectionMap_agree F t H i j V hi hj s

def globalFrameSectionMap (cover : (⨆ i,C i)=⊤) (H : SameNativeSectionTransitions F t) : M⟶N :=
  glueNative C cover (compatibleFrameSectionMap F t H)

theorem globalFrameSectionMap_on_chart (cover : (⨆ i,C i)=⊤)
    (H : SameNativeSectionTransitions F t) (i : ι) (V : X.Opens) (hV : V≤C i)
    (r : Γ(X,V)) :
    (globalFrameSectionMap F t cover H).app V (r • F.on i V hV)=r • targetOn t i V hV := by
  refine (glueNative_app_on_arbitrary_subopen C cover (compatibleFrameSectionMap F t H)
    i V hV _).trans ?_
  change localFrameSectionMap F t i V hV (r • F.on i V hV)=r • targetOn t i V hV
  exact localFrameSectionMap_on_scalar F t i V hV r

end EPI.ActualNativeSingleFrameSectionMapGlue
