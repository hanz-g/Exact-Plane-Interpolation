import EPINativeMatchedPoleNowhereZero
import EPINativeMatchedPoleFirstOrderFixedRow

/-! The original geometric pole.along row and actual supplied theta are unchanged. The rigid
selected lift calculation is in the separate actual-row leaf and the matched section is
constructed by the affine construction. -/
namespace EPI.NativeMatchedPoleFirstOrder
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u

theorem actual_native_matched_pole_first_order
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    (q₀ q : Spec (.of k) ⟶ X)
    (hq₀ : q₀ ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (hq : q ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (hn : q (IsLocalRing.closedPoint k) ≠ q₀ (IsLocalRing.closedPoint k))
    (M : InvertibleSheaf X) (D : X.IdealSheafData)
    (hE : (q₀.ker^3).IsEffectiveCartier)
    (eA : hE.toInvertibleSheaf.dual.obj ⊗ (q₀.ker^3).sheaf ≅ (𝟙_ X.Modules))
    (w : (eA.inv ≫ (hE.toInvertibleSheaf.dual.obj ◁ (q₀.ker^3).sheafι ≫
      (ρ_ hE.toInvertibleSheaf.dual.obj).hom)) ≫
      (pullbackPushforwardAdjunction (q₀.ker^3).subschemeι).unit.app
        hE.toInvertibleSheaf.dual.obj = 0)
    (hS : (ShortComplex.mk
      (eA.inv ≫ (hE.toInvertibleSheaf.dual.obj ◁ (q₀.ker^3).sheafι ≫
        (ρ_ hE.toInvertibleSheaf.dual.obj).hom))
      ((pullbackPushforwardAdjunction (q₀.ker^3).subschemeι).unit.app
        hE.toInvertibleSheaf.dual.obj) w).ShortExact)
    (θ : (Scheme.Modules.pullback (q₀.ker^3).subschemeι).obj M.obj ≅
      (Scheme.Modules.pullback (q₀.ker^3).subschemeι).obj hE.toInvertibleSheaf.dual.obj)
    (l : Γ(hE.toInvertibleSheaf.dual.obj,⊤)) (y : Γ(M.obj ⊗ D.sheaf,⊤))
    (hL₁ : (q.ker^1).subschemeι.pullbackSectionsLE hE.toInvertibleSheaf.dual.obj
      ⊤ ⊤ (q.ker^1).subschemeι.preimage_top.ge l = 0)
    (hL₂ : (q.ker^2).subschemeι.pullbackSectionsLE hE.toInvertibleSheaf.dual.obj
      ⊤ ⊤ (q.ker^2).subschemeι.preimage_top.ge l ≠ 0)
    (hM₁ : let i : M.obj ⊗ D.sheaf ⟶ M.obj :=
        M.obj ◁ D.sheafι ≫ (ρ_ M.obj).hom
      (q.ker^1).subschemeι.pullbackSectionsLE M.obj ⊤ ⊤
        (q.ker^1).subschemeι.preimage_top.ge (i.app ⊤ y) = 0)
    (hCover : let i : M.obj ⊗ D.sheaf ⟶ M.obj :=
        M.obj ◁ D.sheafι ≫ (ρ_ M.obj).hom
      ∀ z : X, z ∉ hE.toInvertibleSheaf.dual.obj.nonvanishingLocus l →
        z ≠ q (IsLocalRing.closedPoint k) → z ∈ M.obj.nonvanishingLocus (i.app ⊤ y))
    (hθ : let e := (q₀.ker^3).subschemeι
      let i : M.obj ⊗ D.sheaf ⟶ M.obj := M.obj ◁ D.sheafι ≫ (ρ_ M.obj).hom
      θ.hom.app ⊤ (e.pullbackSectionsLE M.obj ⊤ ⊤ e.preimage_top.ge (i.app ⊤ y)) =
        e.pullbackSectionsLE hE.toInvertibleSheaf.dual.obj ⊤ ⊤ e.preimage_top.ge l) :
    let E := q₀.ker^3
    let e := E.subschemeι
    let L := hE.toInvertibleSheaf.dual
    let Q : X.Modules := (pushforward e).obj ((Scheme.Modules.pullback e).obj L.obj)
    let pole : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) Q :=
      ⟨L.obj,eA.inv ≫ (L.obj ◁ E.sheafι ≫ (ρ_ L.obj).hom),
        (pullbackPushforwardAdjunction e).unit.app L.obj,w,hS⟩
    let b : M.obj ⟶ Q := (pullbackPushforwardAdjunction e).unit.app M.obj ≫
      (pushforward e).map θ.hom
    let R := pole.along b
    MatchedPoleFirstOrderData k M R D q L.obj (CategoryTheory.Limits.pullback.fst pole.p b) l y := by
  let E := q₀.ker^3
  let e := E.subschemeι
  let L := hE.toInvertibleSheaf.dual
  let Q : X.Modules := (pushforward e).obj ((Scheme.Modules.pullback e).obj L.obj)
  let pole : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) Q :=
    ⟨L.obj,eA.inv ≫ (L.obj ◁ E.sheafι ≫ (ρ_ L.obj).hom),
      (pullbackPushforwardAdjunction e).unit.app L.obj,w,hS⟩
  let b : M.obj ⟶ Q := (pullbackPushforwardAdjunction e).unit.app M.obj ≫
    (pushforward e).map θ.hom
  let R := pole.along b
  obtain ⟨x,hxJet,hxL,hxM,hx1,hx2,v₀,hv₀,_⟩ :=
    EPI.NativeMatchedPoleNowhereZero.actual_native_matched_pole_nowhere_zero
      k q₀ q hq₀ hq hn M D hE eA w hS θ l y hL₁ hL₂ hM₁ hCover hθ
  exact actual_native_fixed_matched_pole_first_order k M R D q hq L.obj
    (CategoryTheory.Limits.pullback.fst pole.p b) l y x hxJet hxL hxM hx1 hx2 v₀ hv₀

end
end EPI.NativeMatchedPoleFirstOrder
