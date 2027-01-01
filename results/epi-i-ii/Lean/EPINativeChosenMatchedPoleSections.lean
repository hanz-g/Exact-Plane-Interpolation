import EPINativeChosenPolePencils
import EPINativeMovingPoleSimpleSection
import EPINativeMovingPoleMatchingSection
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal

/-! Existence of the actual matching pair of moving sections on one and the
same marked genus-two curve. Choose q₀ once by its canonical ordinary
test, then R₁ once in the two ordinary pencil loci with the actual marked
nonvanishing exclusions. The complementary section is chosen for that ℓ;
θ matches their full native triple restrictions, not only residue values.
The two injectivities are retained for exactly the two modules needed by
the later fixed-θ pole row. -/
namespace EPI.NativeChosenMatchedPoleSections
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open scoped AlgebraicGeometry
universe u

structure ChosenMatchedPoleSectionsData (k : Type u) [Field k]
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
                  e.pullbackSectionsLE L.obj ⊤ ⊤ e.preimage_top.ge l

theorem actual_native_chosen_matched_pole_sections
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
    ChosenMatchedPoleSectionsData k p M := by
  obtain ⟨q₀,hq₀,hn₀,hCan,hE,he,hDE,hGen,hL,hN,_,_⟩ :=
    EPI.NativeChosenPolePencils.actual_native_chosen_pole_pencils k p hp hg M hm hD hd
  let D := p.ker^3
  let E := q₀.ker^3
  let L := hE.toInvertibleSheaf.dual
  let W := M.tensorProduct hD.toInvertibleSheaf
  let N := W.tensorProduct hE.toInvertibleSheaf
  obtain ⟨q,hq,hnp,hnq,hLJet,hNJet,l,hl,hL₁,hL₂,hqNot,hlP,hlQ,hFin⟩ :=
    EPI.NativeMovingPoleSimpleSection.actual_native_moving_pole_simple_section
      k p q₀ hp hq₀ L N hGen hL hN
  let j₂ := (q.ker^2).subschemeι
  let eW : W.obj ≅ M.obj ⊗ D.sheaf :=
    InvertibleSheaf.tensorProductObjIso M hD.toInvertibleSheaf
  let eN : N.obj ≅ W.obj ⊗ E.sheaf :=
    InvertibleSheaf.tensorProductObjIso W hE.toInvertibleSheaf
  let eK : N.obj ≅ (M.obj ⊗ D.sheaf) ⊗ E.sheaf :=
    eN ≪≫ whiskerRightIso eW E.sheaf
  let K : X.Modules := (M.obj ⊗ D.sheaf) ⊗ E.sheaf
  have hEvalK : Function.Injective (j₂.pullbackSectionsLE K ⊤ ⊤ j₂.preimage_top.ge) := by
    intro x y h
    apply (ConcreteCategory.bijective_of_isIso (eK.inv.app ⊤)).injective
    apply hNJet
    have hx := j₂.pullbackSectionsLE_naturality K ⊤ ⊤ j₂.preimage_top.ge eK.inv x
    have hy := j₂.pullbackSectionsLE_naturality K ⊤ ⊤ j₂.preimage_top.ge eK.inv y
    exact hx.symm.trans ((congrArg (fun z : Γ((Scheme.Modules.pullback j₂).obj K,⊤) =>
      ((Scheme.Modules.pullback j₂).map eK.inv).app ⊤ z) h).trans hy)
  obtain ⟨y,hyW,hyM,hCover,hyQ,θ,hθ⟩ :=
    EPI.NativeMovingPoleMatchingSection.actual_native_moving_pole_matching_section
      k hg p q₀ q hp hq₀ hq hn₀ hnq M L hm hD hd l hlP hlQ hFin
  refine ⟨?_⟩
  exact ⟨q₀,hq₀,hn₀,hCan,hE,he,hDE,q,hq,hnp,hnq,hLJet,hEvalK,
    l,hl,hL₁,hL₂,hqNot,hlP,hlQ,hFin,y,hyW,hyM,hCover,hyQ,θ,hθ⟩

end
end EPI.NativeChosenMatchedPoleSections
