import EPINativeProjectedKernelFirstOrderEvaluation
import EPINativeProjectedKernelPointEvaluation
import EPINativeIdealLiftSquare
import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact

/-! This rigid actual-row leaf combines an actual selected section and its
nowhere-zero ideal lift with the native B₀ point-kernel and first-order
evaluation. It changes neither row nor marked point. The original
pole.along presentation is introduced only in the geometric caller. -/
namespace EPI.NativeMatchedPoleFirstOrder
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u

structure MatchedPoleFirstOrderData
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (M : InvertibleSheaf X)
    (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
    (D : X.IdealSheafData) (q : Spec (.of k) ⟶ X)
    (L : X.Modules) (fst : R.E ⟶ L) (l : Γ(L,⊤))
    (y : Γ(M.obj ⊗ D.sheaf,⊤)) : Prop where
  data :
    let _ : Module k Γ(R.E,⊤) := Scheme.Modules.globalSectionsBaseModule k X R.E
    ∀ (B₀ : Submodule k Γ(R.E,⊤)) [Module.Finite k B₀],
      Module.finrank k B₀ = 4 →
      Function.Bijective (fun x : B₀ => (q.ker^2).subschemeι.pullbackSectionsLE R.E
        ⊤ ⊤ (q.ker^2).subschemeι.preimage_top.ge x.val) →
      (∀ x : Γ(R.E,⊤), x ∈ B₀ ↔
        ((Scheme.Modules.pullback D.subschemeι).map R.p).app ⊤
          (D.subschemeι.pullbackSectionsLE R.E ⊤ ⊤ D.subschemeι.preimage_top.ge x) = 0) →
      let J := q.ker^1
      let j := J.subschemeι
      let _ : J.subscheme.Over (Spec (.of k)) := ⟨j ≫ (X ↘ Spec (.of k))⟩
      let W : X.Modules := R.E ⊗ J.sheaf
      let _ : Module k Γ(W,⊤) := Scheme.Modules.globalSectionsBaseModule k X W
      let inc : W ⟶ R.E := R.E ◁ J.sheafι ≫ (ρ_ R.E).hom
      ∃ B_q : Submodule k B₀, Module.Finite k B_q ∧ Module.finrank k B_q = 2 ∧
        (∀ x : B₀, x ∈ B_q ↔ j.pullbackSectionsLE R.E ⊤ ⊤ j.preimage_top.ge x.val = 0) ∧
        ∃ d : B_q →ₗ[k] Γ((Scheme.Modules.pullback j).obj W,⊤),
          Function.Bijective d ∧
          (∀ x : B_q, ∃! v : Γ(W,⊤), (Scheme.Modules.Hom.app (X := X) inc ⊤) v = x.val.val ∧
            d x = j.pullbackSectionsLE W ⊤ ⊤ j.preimage_top.ge v) ∧
          ∃ z : B_q,
            (Scheme.Modules.Hom.app (X := X) fst ⊤) z.val.val = l ∧
            (Scheme.Modules.Hom.app (X := X) R.p ⊤) z.val.val =
              (M.obj ◁ D.sheafι ≫ (ρ_ M.obj).hom).app ⊤ y ∧
            (q.ker^2).subschemeι.pullbackSectionsLE R.E ⊤ ⊤
              (q.ker^2).subschemeι.preimage_top.ge z.val.val ≠ 0 ∧
            ∃ v : Γ(W,⊤), (Scheme.Modules.Hom.app (X := X) inc ⊤) v = z.val.val ∧
              d z = j.pullbackSectionsLE W ⊤ ⊤ j.preimage_top.ge v ∧
              ∀ x : X, (X.fromSpecResidueField x).pullbackSections W ⊤ v ≠ 0

theorem actual_native_fixed_matched_pole_first_order
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    (M : InvertibleSheaf X)
    (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
    (D : X.IdealSheafData)
    (q : Spec (.of k) ⟶ X) (hq : q ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (L : X.Modules) (fst : R.E ⟶ L)
    (l : Γ(L,⊤)) (y : Γ(M.obj ⊗ D.sheaf,⊤))
    (x : Γ(R.E,⊤))
    (hxJet : ((Scheme.Modules.pullback D.subschemeι).map R.p).app ⊤
      (D.subschemeι.pullbackSectionsLE R.E ⊤ ⊤ D.subschemeι.preimage_top.ge x) = 0)
    (hxL : (Scheme.Modules.Hom.app (X := X) fst ⊤) x = l)
    (hxM : (Scheme.Modules.Hom.app (X := X) R.p ⊤) x =
      (M.obj ◁ D.sheafι ≫ (ρ_ M.obj).hom).app ⊤ y)
    (hx1 : q.ker.subschemeι.pullbackSectionsLE R.E ⊤ ⊤
      q.ker.subschemeι.preimage_top.ge x = 0)
    (hx2 : (q.ker^2).subschemeι.pullbackSectionsLE R.E ⊤ ⊤
      (q.ker^2).subschemeι.preimage_top.ge x ≠ 0)
    (v₀ : Γ(R.E ⊗ q.ker.sheaf,⊤))
    (hv₀ : (Scheme.Modules.Hom.app (X := X)
      (R.E ◁ q.ker.sheafι ≫ (ρ_ R.E).hom) ⊤) v₀ = x ∧
      ∀ z : X, (X.fromSpecResidueField z).pullbackSections
        (R.E ⊗ q.ker.sheaf) ⊤ v₀ ≠ 0) :
    MatchedPoleFirstOrderData k M R D q L fst l y := by
  let J := q.ker^1
  let j := J.subschemeι
  let W : X.Modules := R.E ⊗ J.sheaf
  let inc : W ⟶ R.E := R.E ◁ J.sheafι ≫ (ρ_ R.E).hom
  have hJoint (I : X.IdealSheafData) (hI : I = q.ker) :
      I.subschemeι.pullbackSectionsLE R.E ⊤ ⊤ I.subschemeι.preimage_top.ge x = 0 ∧
        ∃ u : Γ(R.E ⊗ I.sheaf,⊤), (Scheme.Modules.Hom.app (X := X)
          (R.E ◁ I.sheafι ≫ (ρ_ R.E).hom) ⊤) u = x ∧
          ∀ z : X, (X.fromSpecResidueField z).pullbackSections
            (R.E ⊗ I.sheaf) ⊤ u ≠ 0 := by
    subst I
    exact ⟨hx1,v₀,hv₀⟩
  obtain ⟨hx1',v,hvLift,hvNZ⟩ := hJoint J (pow_one _)
  have hU : Scheme.Modules.isFiniteLocallyFree X (SheafOfModules.unit X.ringCatSheaf) :=
    (Scheme.Modules.isFiniteLocallyFree X).prop_unit
  let M₀ := (InvertibleSheaf.toFiniteLocallyFree X).obj M
  have hV : Scheme.Modules.isFiniteLocallyFree X R.E :=
    (Scheme.Modules.isFiniteLocallyFree X).prop_X₂_of_shortExact R.short hU M₀.property
  let V : FiniteLocallyFreeSheaf X := ⟨R.E,hV⟩
  have hInc : Function.Injective ((Scheme.Modules.Hom.app (X := X) inc ⊤)) :=
    EPI.NativeProjectedClosedJet.idealApp_injective J V
  refine ⟨?_⟩
  intro _scalar B₀ hFinite h4 hDouble hMem₀
  let : Module k Γ(R.E,⊤) := Scheme.Modules.globalSectionsBaseModule k X R.E
  let : Module.Finite k B₀ := hFinite
  obtain ⟨_,_,_,B_q,hFin,h2,hMem⟩ :=
    (EPI.NativeProjectedClosedJet.actual_native_projected_kernel_point_evaluation
      k M R q hq).data B₀ h4 hDouble
  let : Module.Finite k B_q := hFin
  let x₀ : B₀ := ⟨x,(hMem₀ x).mpr hxJet⟩
  let z : B_q := ⟨x₀,(hMem x₀).mpr hx1'⟩
  let : J.subscheme.Over (Spec (.of k)) := ⟨j ≫ (X ↘ Spec (.of k))⟩
  let : Module k Γ(W,⊤) := Scheme.Modules.globalSectionsBaseModule k X W
  obtain ⟨d,hd,hRead⟩ :=
    EPI.NativeProjectedClosedJet.actual_native_projected_kernel_first_order_evaluation
      k M R q hq B₀ B_q h2 hDouble.injective hMem
  obtain ⟨v',hv',_⟩ := hRead z
  have hvEq : v' = v := hInc (hv'.1.trans hvLift.symm)
  have hDeriv : d z = j.pullbackSectionsLE W ⊤ ⊤ j.preimage_top.ge v :=
    hv'.2.trans (congrArg (j.pullbackSectionsLE W ⊤ ⊤ j.preimage_top.ge) hvEq)
  exact ⟨B_q,hFin,h2,hMem,d,hd,hRead,z,hxL,hxM,hx2,v,hvLift,hDeriv,hvNZ⟩

end
end EPI.NativeMatchedPoleFirstOrder
