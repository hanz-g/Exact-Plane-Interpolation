import TauCeti.AlgebraicGeometry.Scheme.Opens
import EPIActualAffineOpenSpecRingRead
/-! Naturality of the actual affine open coefficient read under a
literal commuting Spec restriction square. Applies to any existing
actual structural section, in particular the old τ/row ratio on
a genuine smaller native Rees chart. -/
noncomputable section
namespace EPI.ActualAffineOpenSpecRingRead
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
theorem actual_affine_open_Spec_read_restriction
    {R S : CommRingCat.{u}} {Y : Scheme.{u}}
    (a : Spec R ⟶ Y) [IsOpenImmersion a] (b : Spec S ⟶ Y) [IsOpenImmersion b]
    (ρ : R ⟶ S) (h : b=Spec.map ρ≫a)
    (U V : Y.Opens) (hU : a.opensRange=U) (hV : b.opensRange=V)
    (l : V≤U) (hu : (⊤ : (Spec R).Opens)≤a⁻¹ᵁ U) (hv : (⊤ : (Spec S).Opens)≤b⁻¹ᵁ V)
    (s : Γ(Y,U)) :
    actualAffineOpenSpecRead b V hV hv (Y.presheaf.map (homOfLE l).op s) =
      ρ (actualAffineOpenSpecRead a U hU hu s) := by
  let c := Spec.map ρ
  let hb : (⊤ : (Spec S).Opens)≤b⁻¹ᵁ U := hv.trans (b.preimage_mono l)
  let hb' : (⊤ : (Spec S).Opens)≤(c≫a)⁻¹ᵁ U :=
    (congrArg (fun f : Spec S ⟶ Y => (⊤ : (Spec S).Opens)≤f⁻¹ᵁ U) h).mp hb
  let hc : (⊤ : (Spec S).Opens)≤c⁻¹ᵁ (⊤ : (Spec R).Opens) := le_top
  let E := Scheme.ΓSpecIso S
  have hTop : c.appLE ⊤ ⊤ hc=c.appTop := c.appLE_eq_app
  have hComp : a.appLE U ⊤ hu≫c.appTop=(c≫a).appLE U ⊤ hb' :=
    (congrArg (fun e => a.appLE U ⊤ hu≫e) hTop.symm).trans
      (Scheme.Hom.appLE_comp_appLE c a U ⊤ ⊤ hu hc)
  have hres := ConcreteCategory.congr_hom (b.map_appLE hv (homOfLE l).op) s
  have hmap := ConcreteCategory.congr_hom (Scheme.Hom.congr_appLE _ h U ⊤ hb hb') s
  have hNat := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality ρ) (a.appLE U ⊤ hu s)
  change E.hom (b.appLE V ⊤ hv (Y.presheaf.map (homOfLE l).op s))=
    ρ ((Scheme.ΓSpecIso R).hom (a.appLE U ⊤ hu s))
  exact (congrArg E.hom (hres.trans hmap)).trans
    ((congrArg E.hom (ConcreteCategory.congr_hom hComp.symm s)).trans hNat)
end EPI.ActualAffineOpenSpecRingRead
