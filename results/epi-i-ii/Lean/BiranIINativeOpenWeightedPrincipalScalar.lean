import BiranIINativeOpenWeightedLineInclusionImage
import Mathlib.RingTheory.Ideal.Span

/-! The actual pulled weighted-to-unweighted line multiplication,
in ANY two actual frames, has as its scalar a generator of the
actual inverse-image ideal. If that ideal is principal with the
specified radial generator, the scalar is that generator times
a true unit. This calibrates the FULL weighted line, not merely a
trivialization of the ideal sheaf or an abstract rank. All scalars
are in the actual global function ring and all module morphisms
are read in the actual sectionwise ModuleCat. -/
namespace BiranII.NativeOpenWeightedPrincipalScalar
open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.IdealSheafData
open BiranII.NativeOpenWeightedLineInclusionImage BiranII.NativeIdealLineMultiplication
open EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_open_weighted_principal_scalar_factor
    {X Y : Scheme.{u}} (v : X ⟶ Y) [IsOpenImmersion v]
    (I : Y.IdealSheafData) (M : Y.Modules)
    (eM : (pullback v).obj M ≅ SheafOfModules.unit X.ringCatSheaf)
    (eL : (pullback v).obj (siteTensor M I.sheaf) ≅
      SheafOfModules.unit X.ringCatSheaf)
    [IsDomain Γ(X,⊤)] (x : Γ(X,⊤))
    (hI : (I.comap v).sections ⊤ = Ideal.span ({x} : Set Γ(X,⊤))) :
    let U := v ''ᵁ (⊤ : X.Opens)
    ∀ _eU : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ M.restrict U.ι,
      ∃ u : (Γ(X,⊤))ˣ,
        ∀ z : Γ((pullback v).obj (siteTensor M I.sheaf),⊤),
          (show Γ(X,⊤) from eM.hom.app ⊤
            (((pullback v).map (nativeIdealLineMultiplication I M)).app ⊤ z)) =
            x * (u : Γ(X,⊤)) * (show Γ(X,⊤) from eL.hom.app ⊤ z) := by
  intro U eU
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let L := (pullback v).obj (siteTensor M I.sheaf)
  let μ := (pullback v).map (nativeIdealLineMultiplication I M)
  let c (z : Γ(L,⊤)) : Γ(X,⊤) := eM.hom.app ⊤ (μ.app ⊤ z)
  let f (r : Γ(X,⊤)) : Γ(X,⊤) := c (eL.inv.app ⊤ (show Γ(O,⊤) from r))
  have hFrame (z : Γ(L,⊤)) :
      eL.inv.app ⊤ (eL.hom.app ⊤ z) = z :=
    congrArg (fun q : L ⟶ L => Scheme.Modules.Hom.app q ⊤ z) eL.hom_inv_id
  have hMul (r : Γ(X,⊤)) : f r = r * f 1 := by
    let o : Γ(X,⊤) := 1
    let z : Γ(L,⊤) := eL.inv.app ⊤ (show Γ(O,⊤) from o)
    have hz : eL.inv.app ⊤ (show Γ(O,⊤) from r) = r • z := by
      have h := (eL.inv.val.app (Opposite.op (⊤ : X.Opens))).hom.map_smul
        r (show Γ(O,⊤) from o)
      change eL.inv.app ⊤ (show Γ(O,⊤) from r * o) = r • z at h
      exact (congrArg (fun a : Γ(X,⊤) =>
        eL.inv.app ⊤ (show Γ(O,⊤) from a)) (mul_one r).symm).trans h
    have hμ : μ.app ⊤ (r • z) = r • μ.app ⊤ z :=
      (μ.val.app (Opposite.op (⊤ : X.Opens))).hom.map_smul r z
    have he : (show Γ(X,⊤) from eM.hom.app ⊤ (r • μ.app ⊤ z)) =
        r * (show Γ(X,⊤) from eM.hom.app ⊤ (μ.app ⊤ z)) :=
      (eM.hom.val.app (Opposite.op (⊤ : X.Opens))).hom.map_smul r (μ.app ⊤ z)
    change c (eL.inv.app ⊤ (show Γ(O,⊤) from r)) = _
    rw [hz]
    change (show Γ(X,⊤) from eM.hom.app ⊤ (μ.app ⊤ (r • z))) = _
    rw [hμ]
    exact he
  have hImage : Set.range c = ((I.comap v).sections ⊤ : Set Γ(X,⊤)) :=
    actual_native_open_weighted_line_inclusion_image v I M eM eU
  have hRange : Set.range f = (Ideal.span ({x} : Set Γ(X,⊤)) : Set Γ(X,⊤)) := by
    rw [← hI,← hImage]
    apply Set.ext (α := Γ(X,⊤))
    intro r
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨eL.inv.app ⊤ (show Γ(O,⊤) from s),rfl⟩
    · rintro ⟨z,rfl⟩
      refine ⟨(show Γ(X,⊤) from eL.hom.app ⊤ z),?_⟩
      change c (eL.inv.app ⊤ (eL.hom.app ⊤ z)) = c z
      exact congrArg c (hFrame z)
  have hf₁ : f 1 ∈ Set.range f := ⟨1,rfl⟩
  have hf₁' : f 1 ∈ Ideal.span ({x} : Set Γ(X,⊤)) := by
    change f 1 ∈ (Ideal.span ({x} : Set Γ(X,⊤)) : Set Γ(X,⊤))
    rw [← hRange]
    exact hf₁
  have h₁ : x ∣ f 1 := Ideal.mem_span_singleton.mp hf₁'
  have hx : x ∈ Set.range f := by
    rw [hRange]
    exact (show x ∈ Ideal.span ({x} : Set Γ(X,⊤)) from
      Ideal.subset_span (Set.mem_singleton x))
  obtain ⟨r,hr⟩ := hx
  have h₂ : f 1 ∣ x :=
    ⟨r,hr.symm.trans ((hMul r).trans (mul_comm _ _))⟩
  obtain ⟨u,hu⟩ := dvd_dvd_iff_associated.mp ⟨h₁,h₂⟩
  refine ⟨u,?_⟩
  intro z
  let r : Γ(X,⊤) := eL.hom.app ⊤ z
  have hfz : f r = c z := by
    change c (eL.inv.app ⊤ (eL.hom.app ⊤ z)) = c z
    exact congrArg c (hFrame z)
  change c z = x * (u : Γ(X,⊤)) * r
  have heq : r * f 1 = r * (x * (u : Γ(X,⊤))) :=
    congrArg (fun s : Γ(X,⊤) => r * s) hu.symm
  have hcomm : r * (x * (u : Γ(X,⊤))) = x * (u : Γ(X,⊤)) * r := by
    ac_rfl
  exact hfz.symm.trans ((hMul r).trans (heq.trans hcomm))

end
end BiranII.NativeOpenWeightedPrincipalScalar
