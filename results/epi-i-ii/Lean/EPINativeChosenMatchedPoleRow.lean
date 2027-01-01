import EPINativeChosenMatchedPoleSections
import EPINativeFixedPoleDoublePoint

/-! One actual matched choice supplies the literal pole.along row, its
actual projected 3P kernel and the same R₁ double-jet isomorphism.
There is no second choice of θ, q₀ or R₁. The full original matched
sections and their native jet and cover equations are retained for
the independently proved matched-pole nowhere-zero consumer. -/
namespace EPI.NativeChosenMatchedPoleRow
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open scoped AlgebraicGeometry
universe u

structure ChosenMatchedPoleRowData (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    (p : Spec (.of k) ⟶ X) (M : InvertibleSheaf X) : Prop where
  data :
    ∃ q₀ : Spec (.of k) ⟶ X, q₀ ≫ (X ↘ Spec (.of k)) = 𝟙 _ ∧
      q₀ (IsLocalRing.closedPoint k) ≠ p (IsLocalRing.closedPoint k) ∧
      Function.Injective ((q₀.ker^2).subschemeι.pullbackSectionsLE
        (InvertibleSheaf.relativeDifferentials k X).obj ⊤ ⊤
        (q₀.ker^2).subschemeι.preimage_top.ge) ∧
      ∃ hE : (q₀.ker^3).IsEffectiveCartier,
        hE.toInvertibleSheaf.eulerDegree k = -3 ∧
        (p.ker^3).comap (q₀.ker^3).subschemeι = ⊤ ∧
        let D := p.ker^3
        let E := q₀.ker^3
        let L := hE.toInvertibleSheaf.dual
        let e := E.subschemeι
        ∃ q : Spec (.of k) ⟶ X, q ≫ (X ↘ Spec (.of k)) = 𝟙 _ ∧
          q (IsLocalRing.closedPoint k) ≠ p (IsLocalRing.closedPoint k) ∧
          q (IsLocalRing.closedPoint k) ≠ q₀ (IsLocalRing.closedPoint k) ∧
          let j := (q.ker^1).subschemeι
          let j₂ := (q.ker^2).subschemeι
          Function.Injective (j₂.pullbackSectionsLE L.obj ⊤ ⊤ j₂.preimage_top.ge) ∧
          Function.Injective (j₂.pullbackSectionsLE ((M.obj ⊗ D.sheaf) ⊗ E.sheaf)
            ⊤ ⊤ j₂.preimage_top.ge) ∧
          ∃ l : Γ(L.obj,⊤), l ≠ 0 ∧
            j.pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge l = 0 ∧
            j₂.pullbackSectionsLE L.obj ⊤ ⊤ j₂.preimage_top.ge l ≠ 0 ∧
            q (IsLocalRing.closedPoint k) ∉ L.obj.nonvanishingLocus l ∧
            p (IsLocalRing.closedPoint k) ∈ L.obj.nonvanishingLocus l ∧
            q₀ (IsLocalRing.closedPoint k) ∈ L.obj.nonvanishingLocus l ∧
            ((L.obj.nonvanishingLocus l : Set X)ᶜ).Finite ∧
            ∃ y : Γ(M.obj ⊗ D.sheaf,⊤),
              let i : M.obj ⊗ D.sheaf ⟶ M.obj := M.obj ◁ D.sheafι ≫ (ρ_ M.obj).hom
              let m := i.app ⊤ y
              j.pullbackSectionsLE (M.obj ⊗ D.sheaf) ⊤ ⊤ j.preimage_top.ge y = 0 ∧
              j.pullbackSectionsLE M.obj ⊤ ⊤ j.preimage_top.ge m = 0 ∧
              (∀ x : X, x ∉ L.obj.nonvanishingLocus l →
                x ≠ q (IsLocalRing.closedPoint k) → x ∈ M.obj.nonvanishingLocus m) ∧
              q₀ (IsLocalRing.closedPoint k) ∈ M.obj.nonvanishingLocus m ∧
              ∃ θ : (Scheme.Modules.pullback e).obj M.obj ≅ (Scheme.Modules.pullback e).obj L.obj,
                θ.hom.app ⊤ (e.pullbackSectionsLE M.obj ⊤ ⊤ e.preimage_top.ge m) =
                  e.pullbackSectionsLE L.obj ⊤ ⊤ e.preimage_top.ge l ∧
                let F := Scheme.Modules.pullback e
                let Q : X.Modules := (pushforward e).obj (F.obj L.obj)
                let uL : L.obj ⟶ Q := (pullbackPushforwardAdjunction e).unit.app L.obj
                ∃ (eA : L.obj ⊗ E.sheaf ≅ (𝟙_ X.Modules))
                  (w : (eA.inv ≫ (L.obj ◁ E.sheafι ≫ (ρ_ L.obj).hom)) ≫ uL = 0)
                  (hS : (ShortComplex.mk (eA.inv ≫ (L.obj ◁ E.sheafι ≫ (ρ_ L.obj).hom)) uL w).ShortExact),
                  let pole : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) Q :=
                    ⟨L.obj,eA.inv ≫ (L.obj ◁ E.sheafι ≫ (ρ_ L.obj).hom),uL,w,hS⟩
                  let b : M.obj ⟶ Q := (pullbackPushforwardAdjunction e).unit.app M.obj ≫
                    (pushforward e).map θ.hom
                  let R := pole.along b
                  Function.Surjective (fun u : Γ(M.obj ⊗ D.sheaf,⊤) => b.app ⊤ (i.app ⊤ u)) ∧
                  let _ : (q.ker^2).subscheme.Over (Spec (.of k)) := ⟨j₂ ≫ (X ↘ Spec (.of k))⟩
                  let _ : Module k Γ(R.E,⊤) := Scheme.Modules.globalSectionsBaseModule k X R.E
                  ∃ B₀ : Submodule k Γ(R.E,⊤),
                    Module.Finite k Γ(R.E,⊤) ∧ Module.Finite k B₀ ∧
                    (∀ x : Γ(R.E,⊤), x ∈ B₀ ↔
                      ((Scheme.Modules.pullback D.subschemeι).map R.p).app ⊤
                        (D.subschemeι.pullbackSectionsLE R.E ⊤ ⊤ D.subschemeι.preimage_top.ge x) = 0) ∧
                    Module.finrank k B₀ = 4 ∧
                    Module.Finite k Γ((Scheme.Modules.pullback j₂).obj R.E,⊤) ∧
                    Module.finrank k Γ((Scheme.Modules.pullback j₂).obj R.E,⊤) = 4 ∧
                    Function.Bijective (fun x : B₀ =>
                      j₂.pullbackSectionsLE R.E ⊤ ⊤ j₂.preimage_top.ge x.val)

theorem actual_native_chosen_matched_pole_row
    (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
    [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (p : Spec (.of k) ⟶ X)
    (hp : p ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (hg : Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) = 2)
    (M : InvertibleSheaf X) (hm : M.eulerDegree k = 9)
    (hD : (p.ker^3).IsEffectiveCartier)
    (hd : hD.toInvertibleSheaf.eulerDegree k = -3) :
    ChosenMatchedPoleRowData k p M := by
  obtain ⟨q₀,hq₀,hn₀,hCan,hE,he,hDE,q,hq,hnp,hnq,hL,hK,
    l,hl,hL₁,hL₂,hqNot,hlP,hlQ,hFin,y,hyW,hyM,hCover,hyQ,θ,hθ⟩ :=
    (EPI.NativeChosenMatchedPoleSections.actual_native_chosen_matched_pole_sections
      k p hp hg M hm hD hd).data
  obtain ⟨eA,w,hS,hEval,hB⟩ :=
    EPI.NativeFixedPoleDoublePoint.actual_native_fixed_pole_double_point
      k M hm hg p q₀ q hp hq₀ hq hnp hnq hD hE hd he hDE θ hL hK
  refine ⟨?_⟩
  exact ⟨q₀,hq₀,hn₀,hCan,hE,he,hDE,q,hq,hnp,hnq,hL,hK,
    l,hl,hL₁,hL₂,hqNot,hlP,hlQ,hFin,y,hyW,hyM,hCover,hyQ,θ,hθ,
    eA,w,hS,hEval,hB⟩

end
end EPI.NativeChosenMatchedPoleRow
