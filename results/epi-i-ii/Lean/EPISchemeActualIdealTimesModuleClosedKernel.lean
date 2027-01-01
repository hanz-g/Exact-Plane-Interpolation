import EPISchemeActualIdealTimesModule
import TauCeti.AlgebraicGeometry.Modules.Sections

/-! The actual J·M product, including its sheafification inside M, is
annihilated by the native closed unit of the same J. -/

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.SchemeActualIdealTimesModuleClosedKernel

open EPI.SchemeActualIdealTimesModule

universe u
noncomputable section
variable {Y : Scheme.{u}} (J : Y.IdealSheafData) (M : Y.Modules)

abbrev closedUnit :
    M ⟶ (pushforward J.subschemeι).obj ((Scheme.Modules.pullback J.subschemeι).obj M) :=
  (pullbackPushforwardAdjunction J.subschemeι).unit.app M

private theorem rawProduct_le_closedKernel (U : Y.Opens) :
    (sectionProductPresheaf J M).obj (op U) ≤ ((closedUnit J M).appₗ U).ker := by
  let q := closedUnit J M
  change Submodule.span Γ(Y, U) (productGenerators J M U) ≤ (q.appₗ U).ker
  apply Submodule.span_le.mpr
  rintro s ⟨a, ha, t, rfl⟩
  have ha₀ : (J.subschemeι.app U).hom a = 0 := J.mem_sections_iff.mp ha
  let L : J.subscheme.Modules := (Scheme.Modules.pullback J.subschemeι).obj M
  let tZ : Γ(L, J.subschemeι ⁻¹ᵁ U) := q.app U t
  have hq : (show Γ(L, J.subschemeι ⁻¹ᵁ U) from q.app U (a • t)) =
      (J.subschemeι.app U).hom a • tZ :=
    q.app_smul a t
  have hz : (show Γ(L, J.subschemeι ⁻¹ᵁ U) from q.app U (a • t)) = 0 :=
    hq.trans ((congrArg (fun b : Γ(J.subscheme, J.subschemeι ⁻¹ᵁ U) => b • tZ)
      ha₀).trans (zero_smul _ tZ))
  exact LinearMap.mem_ker.mpr ((Scheme.Modules.Hom.appₗ_apply q U (a • t)).trans hz)

/-- This uses the local description of sheafification; it does not
identify presheaf and sheafified sections on an arbitrary open. -/
theorem product_inclusion_closedUnit_app_eq_zero (U : Y.Opens)
    (s : Γ((idealTimesModule J M).toSheafOfModules, U)) :
    (closedUnit J M).app U (Scheme.Modules.Hom.app (X := Y) (inclusion J M) U s) = 0 := by
  let N := sectionProductPresheaf J M
  let q := closedUnit J M
  let Q := (pushforward J.subschemeι).obj ((Scheme.Modules.pullback J.subschemeι).obj M)
  let x : Γ(M, U) := Scheme.Modules.Hom.app (X := Y) (inclusion J M) U s
  have hx : x ∈ N.sheafify.toSubmodule.obj (op U) := s.property
  obtain ⟨S, hS, hLoc⟩ := (N.mem_sheafify_iff).mp hx
  change q.app U x = 0
  refine (SheafOfModules.isSheaf Q).isSeparated _ _ hS _ _ ?_
  intro V f hf
  have hRaw : M.presheaf.map f.op x ∈ (sectionProductPresheaf J M).obj (op V) :=
    hLoc f hf
  have hZero : q.app V (M.presheaf.map f.op x) = 0 :=
    (Scheme.Modules.Hom.appₗ_apply q V _).symm.trans
      (LinearMap.mem_ker.mp (rawProduct_le_closedKernel J M V hRaw))
  have hNat : Q.presheaf.map f.op (q.app U x) = q.app V (M.presheaf.map f.op x) :=
    (q.mapPresheaf.naturality_apply f.op x).symm
  exact hNat.trans (hZero.trans (map_zero (Q.presheaf.map f.op).hom).symm)

/-- The range of the actual component, with its source and target typed
as modules on the same scheme before taking the linear range. -/
abbrev nativeSectionRange {P Q : Y.Modules} (j : P ⟶ Q) (U : Y.Opens) :
    Submodule Γ(Y, U) Γ(Q, U) :=
  LinearMap.range (Scheme.Modules.Hom.appₗ (X := Y) j U)

private theorem nativeSectionRange_le_kernel_of_zero {P Q : Y.Modules}
    (j : P ⟶ M) (q : M ⟶ Q) (U : Y.Opens) (hz : ∀ s : Γ(P, U), q.app U (j.app U s) = 0) :
    nativeSectionRange j U ≤ (q.appₗ U).ker := by
  intro x hx
  change x ∈ LinearMap.range (j.appₗ U) at hx
  obtain ⟨s, rfl⟩ := LinearMap.mem_range.mp hx
  have hj := Scheme.Modules.Hom.appₗ_apply j U s
  have hq := Scheme.Modules.Hom.appₗ_apply q U (j.appₗ U s)
  exact LinearMap.mem_ker.mpr (hq.trans
    ((congrArg (fun z : Γ(M, U) => q.app U z) hj).trans (hz s)))

theorem product_inclusion_range_le_closedKernel (U : Y.Opens) :
    nativeSectionRange (inclusion J M) U ≤ ((closedUnit J M).appₗ U).ker :=
  nativeSectionRange_le_kernel_of_zero (M := M) (inclusion J M) (closedUnit J M) U
    (product_inclusion_closedUnit_app_eq_zero J M U)

end
end EPI.SchemeActualIdealTimesModuleClosedKernel
