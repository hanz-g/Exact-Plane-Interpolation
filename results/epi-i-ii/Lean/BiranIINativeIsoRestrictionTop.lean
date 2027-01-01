import BiranIINativePullbackTopUnitNaturality
import BiranIINativeIsoGroundGlobalSections

/-! Transport the actual restriction of a genuine line module across
the same isomorphism of the strict component and its attaching curve.
The comparison of restrictions is forced by the two actual arrows
and one given module isomorphism; unlike a dimension choice this
retains every section and the actual adjunction unit. -/
namespace BiranII.NativeIsoRestrictionTop
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativePullbackSections
open BiranII.NativePullbackTopUnitNaturality BiranII.NativeIsoGroundGlobalSections
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X X₀ R R₀ : Scheme.{u}}

def nativeIsoRestrictionModuleCompare
    (eX : X ≅ X₀) (eR : R ≅ R₀) (j : R ⟶ X) (j₀ : R₀ ⟶ X₀)
    (h : j ≫ eX.hom = eR.hom ≫ j₀)
    {M : X.Modules} {M₀ : X₀.Modules} (eM : M ≅ (pullback eX.hom).obj M₀) :
    (pullback j).obj M ≅ (pullback eR.hom).obj ((pullback j₀).obj M₀) :=
  (pullback j).mapIso eM ≪≫
    (pullbackComp j eX.hom).app M₀ ≪≫
      (pullbackCongr h).app M₀ ≪≫ ((pullbackComp eR.hom j₀).app M₀).symm

theorem actual_native_iso_restriction_top_compare
    (eX : X ≅ X₀) (eR : R ≅ R₀) (j : R ⟶ X) (j₀ : R₀ ⟶ X₀)
    (h : j ≫ eX.hom = eR.hom ≫ j₀)
    {M : X.Modules} {M₀ : X₀.Modules} (eM : M ≅ (pullback eX.hom).obj M₀)
    (s : Γ(M₀,⊤)) :
    (nativeIsoRestrictionModuleCompare eX eR j j₀ h eM).hom.app ⊤
      (actualNativePullSection j M ⊤
        (eM.inv.app ⊤ (actualNativePullSection eX.hom M₀ ⊤ s))) =
      actualNativePullSection eR.hom ((pullback j₀).obj M₀) ⊤
        (actualNativePullSection j₀ M₀ ⊤ s) := by
  let N := (pullback eX.hom).obj M₀
  let t : Γ(N,⊤) := actualNativePullSection eX.hom M₀ ⊤ s
  let q : Γ(M,⊤) := eM.inv.app ⊤ t
  let a := (pullback j).mapIso eM
  let b := (pullbackComp j eX.hom).app M₀
  let c := (pullbackCongr h).app M₀
  let z := ((pullbackComp eR.hom j₀).app M₀).symm
  have hq : eM.hom.app ⊤ q = t := by
    exact congrArg (fun g : N ⟶ N => g.app ⊤ t) eM.inv_hom_id
  have h₁ : a.hom.app ⊤ (actualNativePullSection j M ⊤ q) =
      actualNativePullSection j N ⊤ t := by
    have hn := actual_native_pullback_top_unit_naturality j eM.hom q
    rw [hq] at hn
    exact hn
  have h₂ : b.hom.app ⊤ (actualNativePullSection j N ⊤ t) =
      actualNativePullSection (j ≫ eX.hom) M₀ ⊤ s :=
    actual_native_pullback_top_unit_comp eX.hom j M₀ s
  have h₃ : c.hom.app ⊤ (actualNativePullSection (j ≫ eX.hom) M₀ ⊤ s) =
      actualNativePullSection (eR.hom ≫ j₀) M₀ ⊤ s :=
    actual_native_pullback_top_unit_congr h M₀ s
  have h₄ : z.hom.app ⊤ (actualNativePullSection (eR.hom ≫ j₀) M₀ ⊤ s) =
      actualNativePullSection eR.hom ((pullback j₀).obj M₀) ⊤
        (actualNativePullSection j₀ M₀ ⊤ s) :=
    actualNativePullSection_comp j₀ eR.hom M₀ ⊤ s
  change z.hom.app ⊤ (c.hom.app ⊤ (b.hom.app ⊤
    (a.hom.app ⊤ (actualNativePullSection j M ⊤ q)))) = _
  rw [h₁,h₂,h₃,h₄]

/-- The actual scheme/module iso transports the fixed outer-section
space to the selected strict-surface section space. Its corresponding
attaching-line comparison uses precisely the module iso just defined. -/
theorem actual_native_iso_restriction_ground_square
    (k : Type u) [Field k]
    [X.Over (Spec (CommRingCat.of k))] [X₀.Over (Spec (CommRingCat.of k))]
    [R.Over (Spec (CommRingCat.of k))] [R₀.Over (Spec (CommRingCat.of k))]
    (eX : X ≅ X₀) (eR : R ≅ R₀) [eX.hom.IsOver (Spec (CommRingCat.of k))]
    [eR.hom.IsOver (Spec (CommRingCat.of k))]
    (j : R ⟶ X) (j₀ : R₀ ⟶ X₀) (h : j ≫ eX.hom = eR.hom ≫ j₀)
    {M : X.Modules} {M₀ : X₀.Modules} (eM : M ≅ (pullback eX.hom).obj M₀) :
    let E := (nativeActualIsoPullbackGroundSections k eX M₀).trans
      (nativeActualModuleIsoGroundSections k eM.symm)
    let F := (nativeActualIsoPullbackGroundSections k eR ((pullback j₀).obj M₀)).trans
      (nativeActualModuleIsoGroundSections k (nativeIsoRestrictionModuleCompare eX eR j j₀ h eM).symm)
    ∀ t : Γ(M₀,⊤), actualNativePullSection j M ⊤ (E t) =
      F (actualNativePullSection j₀ M₀ ⊤ t) := by
  intro E F t
  let C := nativeIsoRestrictionModuleCompare eX eR j j₀ h eM
  let A := (pullback j₀).obj M₀
  let z : Γ(A,⊤) := actualNativePullSection j₀ M₀ ⊤ t
  let v : Γ((pullback eR.hom).obj A,⊤) := actualNativePullSection eR.hom A ⊤ z
  have hE : E t = eM.inv.app ⊤ (actualNativePullSection eX.hom M₀ ⊤ t) := by
    calc
      _ = nativeActualModuleIsoGroundSections k eM.symm
            (nativeActualIsoPullbackGroundSections k eX M₀ t) := rfl
      _ = eM.inv.app ⊤ (nativeActualIsoPullbackGroundSections k eX M₀ t) :=
        actual_native_module_iso_ground_sections_apply k eM.symm _
      _ = _ := congrArg (fun y => eM.inv.app ⊤ y)
        (actual_native_iso_pullback_ground_sections_apply k eX M₀ t)
  have hF : F z = C.inv.app ⊤ v := by
    calc
      _ = nativeActualModuleIsoGroundSections k C.symm
            (nativeActualIsoPullbackGroundSections k eR A z) := rfl
      _ = C.inv.app ⊤ (nativeActualIsoPullbackGroundSections k eR A z) :=
        actual_native_module_iso_ground_sections_apply k C.symm _
      _ = _ := congrArg (fun y => C.inv.app ⊤ y)
        (actual_native_iso_pullback_ground_sections_apply k eR A z)
  have hRaw : C.hom.app ⊤
      (actualNativePullSection j M ⊤ (eM.inv.app ⊤ (actualNativePullSection eX.hom M₀ ⊤ t))) = v :=
    actual_native_iso_restriction_top_compare eX eR j j₀ h eM t
  have hCv : C.hom.app ⊤ (C.inv.app ⊤ v) = v :=
    congrArg (fun f : (pullback eR.hom).obj A ⟶ (pullback eR.hom).obj A => f.app ⊤ v) C.inv_hom_id
  let eC := nativeActualModuleIsoGroundSections k C
  apply eC.injective
  calc
    _ = C.hom.app ⊤ (actualNativePullSection j M ⊤ (E t)) :=
      actual_native_module_iso_ground_sections_apply k C _
    _ = C.hom.app ⊤ (actualNativePullSection j M ⊤
          (eM.inv.app ⊤ (actualNativePullSection eX.hom M₀ ⊤ t))) :=
      congrArg (fun s : Γ(M,⊤) => C.hom.app ⊤ (actualNativePullSection j M ⊤ s)) hE
    _ = v := hRaw
    _ = C.hom.app ⊤ (C.inv.app ⊤ v) := hCv.symm
    _ = C.hom.app ⊤ (F z) := congrArg (fun x => C.hom.app ⊤ x) hF.symm
    _ = _ := (actual_native_module_iso_ground_sections_apply k C (F z)).symm

end
end BiranII.NativeIsoRestrictionTop
