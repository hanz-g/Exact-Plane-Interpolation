import EPISchemeNativeModuleOverlapMapGluing

/-! Convert equality of the actual transition scalars of two systems
of native frames on the same open cover to compatible linear maps.
The existing native gluer does all sheaf gluing. -/
noncomputable section
namespace EPI.SchemeNativeCoverFrameCocycle
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.SchemeNativeModuleOverlapMapGluing
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u v
variable {X : Scheme.{u}} {ι : Type v} {C : ι → X.Opens} {M N : X.Modules}

structure NativeCoverFrames (C : ι → X.Opens) (M : X.Modules) where
  frame : ∀ i, Γ(M,C i)
  basis : ∀ i (U : X.Opens) (hU : U ≤ C i),
    Function.Bijective fun r : Γ(X,U) => r • M.presheaf.map (homOfLE hU).op (frame i)

namespace NativeCoverFrames

abbrev on (F : NativeCoverFrames C M) (i : ι) (U : X.Opens) (hU : U ≤ C i) : Γ(M,U) :=
  M.presheaf.map (homOfLE hU).op (F.frame i)

def linearEquiv (F : NativeCoverFrames C M) (i : ι) (U : X.Opens) (hU : U ≤ C i) :
    Γ(X,U) ≃ₗ[Γ(X,U)] Γ(M,U) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (F.on i U hU)) (F.basis i U hU)

theorem restrict_on (F : NativeCoverFrames C M) (i : ι) {V U : X.Opens}
    (j : V ⟶ U) (hV : V ≤ C i) (hU : U ≤ C i) :
    M.presheaf.map j.op (F.on i U hU) = F.on i V hV := by
  have hh : j ≫ homOfLE hU = homOfLE hV := Subsingleton.elim _ _
  exact (ConcreteCategory.congr_hom
    (M.presheaf.map_comp (homOfLE hU).op j.op) (F.frame i)).symm.trans
    (congrArg (fun k : V ⟶ C i => M.presheaf.map k.op (F.frame i)) hh)

end NativeCoverFrames

abbrev SameNativeFrameTransitions (F : NativeCoverFrames C M) (G : NativeCoverFrames C N) : Prop :=
  ∀ i j, ∃ r : Γ(X,C i ⊓ C j),
    F.on j (C i ⊓ C j) inf_le_right = r • F.on i (C i ⊓ C j) inf_le_left ∧
    G.on j (C i ⊓ C j) inf_le_right = r • G.on i (C i ⊓ C j) inf_le_left

variable (F : NativeCoverFrames C M) (G : NativeCoverFrames C N)

def chartFrameComparison (i : ι) (U : X.Opens) (hU : U ≤ C i) :
    Γ(M,U) →ₗ[Γ(X,U)] Γ(N,U) :=
  (G.linearEquiv i U hU).toLinearMap.comp (F.linearEquiv i U hU).symm.toLinearMap

theorem chartFrameComparison_on_scalar (i : ι) (U : X.Opens) (hU : U ≤ C i)
    (r : Γ(X,U)) :
    chartFrameComparison F G i U hU (r • F.on i U hU) = r • G.on i U hU := by
  let b := F.linearEquiv i U hU
  let d := G.linearEquiv i U hU
  change d (b.symm (b r)) = d r
  exact congrArg d (b.symm_apply_apply r)

private theorem chartFrameComparison_restrict (i : ι) {V U : X.Opens}
    (j : V ⟶ U) (hV : V ≤ C i) (hU : U ≤ C i) (s : Γ(M,U)) :
    chartFrameComparison F G i V hV (M.presheaf.map j.op s) =
      N.presheaf.map j.op (chartFrameComparison F G i U hU s) := by
  let b := F.linearEquiv i U hU
  let a := b.symm s
  have hs : s = a • F.on i U hU := (b.apply_symm_apply s).symm
  rw [hs,Scheme.Modules.map_smul M,F.restrict_on i j hV hU,
    chartFrameComparison_on_scalar,chartFrameComparison_on_scalar,Scheme.Modules.map_smul N,
    G.restrict_on i j hV hU]

private theorem chartFrameComparison_agree (H : SameNativeFrameTransitions F G)
    (i j : ι) (V : X.Opens) (hi : V ≤ C i) (hj : V ≤ C j) (s : Γ(M,V)) :
    chartFrameComparison F G i V hi s = chartFrameComparison F G j V hj s := by
  let U := C i ⊓ C j
  let k : V ⟶ U := homOfLE (le_inf hi hj)
  obtain ⟨r,hF,hG⟩ := H i j
  let a : Γ(X,V) := X.presheaf.map k.op r
  have hF' : F.on j V hj = a • F.on i V hi := by
    have hh := congrArg (M.presheaf.map k.op).hom hF
    rw [F.restrict_on j k hj inf_le_right,Scheme.Modules.map_smul M,
      F.restrict_on i k hi inf_le_left] at hh
    exact hh
  have hG' : G.on j V hj = a • G.on i V hi := by
    have hh := congrArg (N.presheaf.map k.op).hom hG
    rw [G.restrict_on j k hj inf_le_right,Scheme.Modules.map_smul N,
      G.restrict_on i k hi inf_le_left] at hh
    exact hh
  let b := F.linearEquiv j V hj
  let z := b.symm s
  have hs : s = z • F.on j V hj := (b.apply_symm_apply s).symm
  have hs' : s = (z*a) • F.on i V hi :=
    hs.trans ((congrArg (z • ·) hF').trans (mul_smul z a (F.on i V hi)).symm)
  have ht : (z*a) • G.on i V hi = z • G.on j V hj :=
    (mul_smul z a (G.on i V hi)).trans (congrArg (z • ·) hG').symm
  exact (congrArg (chartFrameComparison F G i V hi) hs').trans
    ((chartFrameComparison_on_scalar F G i V hi (z*a)).trans
      (ht.trans ((chartFrameComparison_on_scalar F G j V hj z).symm.trans
        (congrArg (chartFrameComparison F G j V hj) hs).symm)))

def compatibleFrameComparison (H : SameNativeFrameTransitions F G) : CompatibleLinearMaps C M N where
  on := chartFrameComparison F G
  restrict := by
    intro i V U j hV hU s
    exact chartFrameComparison_restrict F G i j hV hU s
  agree i j V hi hj s := chartFrameComparison_agree F G H i j V hi hj s

def globalFrameComparison (cover : (⨆ i, C i) = ⊤) (H : SameNativeFrameTransitions F G) : M ⟶ N :=
  glueNative C cover (compatibleFrameComparison F G H)

theorem globalFrameComparison_on_chart (cover : (⨆ i, C i) = ⊤)
    (H : SameNativeFrameTransitions F G) (i : ι) (V : X.Opens) (hV : V ≤ C i)
    (r : Γ(X,V)) :
    (globalFrameComparison F G cover H).app V (r • F.on i V hV) = r • G.on i V hV := by
  refine (glueNative_app_on_arbitrary_subopen C cover (compatibleFrameComparison F G H) i V hV _).trans ?_
  change chartFrameComparison F G i V hV (r • F.on i V hV) = r • G.on i V hV
  exact chartFrameComparison_on_scalar F G i V hV r

end EPI.SchemeNativeCoverFrameCocycle
