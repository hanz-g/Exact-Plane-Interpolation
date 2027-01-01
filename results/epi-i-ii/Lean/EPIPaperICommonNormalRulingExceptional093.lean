import EPIPaperICommonNormalRulingVertical093

/-! Paper I, Section 2. The actual exceptional scheme with its two projections and their line bundles. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {K : Type u} [Field K] {X Y Z : Scheme.{u}}

section
/-! The actual exceptional subscheme is the scheme-theoretic preimage of the given curve. -/
open Scheme.IdealSheafData
variable (g : Y ⟶ X) [IsClosedImmersion g]

abbrev excIdeal := g.ker.comap g.ker.blowupToBase

theorem exceptional_square :
    ∃ p : (excIdeal g).subscheme ⟶ Y,
      IsPullback p (excIdeal g).subschemeι g g.ker.blowupToBase := by
  let π := g.ker.blowupToBase
  let f := pullback.fst π g
  let i := (excIdeal g).subschemeι
  have : IsClosedImmersion f := inferInstanceAs (IsClosedImmersion (pullback.fst π g))
  have e : i.ker = f.ker := (ker_subschemeι _).trans (ker_fst_of_isClosedImmersion g π).symm
  let m := IsClosedImmersion.lift f i e.ge
  have h : m ≫ f = i := IsClosedImmersion.lift_fac f i e.ge
  have : IsIso m := IsClosedImmersion.isIso_of_ker_eq i f m h e
  refine ⟨m ≫ pullback.snd π g,IsPullback.flip ?_⟩
  refine (IsPullback.of_hasPullback π g).of_iso' (asIso m) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_ ?_ ?_
  · exact h.trans (Category.comp_id i).symm
  · exact (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
end

section
/-! Balance in the actual conormal, on the same realized parameter disk. -/
open EPI.ActualNormalConnecting.Realized
variable [Y.Over (Spec (.of K))] {M : Y.Modules}
    (C : Realized K M) (j : Y ⟶ X) [IsClosedImmersion j]
    (e : BinaryProj K ≅ C.ideal.subscheme)
    (l : L K (-4) ≅ (Scheme.Modules.pullback e.hom).obj (EPI.ActualNormalConnecting.normal C.ideal))
    (Q₀ Q₁ : MvPolynomial (Fin 2) K) (h₀ : Q₀ ∈ G K 2) (h₁ : Q₁ ∈ G K 2)

theorem positive_at_parameter {s : Γ(X,⊤)} {P : C.rows → Prop}
    (r : AtParameter C j s (fun R =>
      OrderedPencil Q₀ Q₁ h₀ h₁ (normalOfConormal (I:=C.ideal) C.cartier e l R) ∧ P R)) :
    Nonempty ((Scheme.Modules.pullback e.hom).obj (C.inFamily j) ≅ L K 2 ⊞ L K 2) := by
  obtain ⟨_,_,_,_,⟨⟨m,_,_⟩,_⟩,_⟩ := r
  exact ⟨balanced_positive (conormalBundle C.cartier) e l (C.inFamily j) m⟩
end

section
/-! Produce the vertical map on the native exceptional scheme. -/
open TauCeti.AlgebraicGeometry.LineBundleClass
variable (g : Y ⟶ X) [IsClosedImmersion g] (e : BinaryProj K ≅ Y)

/-- The full exceptional scheme has both projections. The positive
exceptional ideal pulls back as O(2,1). Establish this independently
of the assertion that the two projections give an isomorphism. -/
theorem exceptional_maps (b : (Scheme.Modules.pullback e.hom).obj
    ((Scheme.Modules.pullback g).obj g.ker.sheaf) ≅ L K 2 ⊞ L K 2) :
    ∃ (p : (excIdeal g).subscheme ⟶ Y) (z : (excIdeal g).subscheme ⟶ fibreLine K),
      IsPullback p (excIdeal g).subschemeι g g.ker.blowupToBase ∧
      z ≫ fibreBase K = (p ≫ e.inv) ≫ ProjCoordinates.ground K 1 ∧
      LineBundleClass.pullback (excIdeal g).subschemeι (mk (excMinus g.ker)) =
        LineBundleClass.pullback (p ≫ e.inv) (mk (binaryLine K 2)) *
        LineBundleClass.pullback z (mk (fibreTwist K 1)) := by
  obtain ⟨p,r⟩ := exceptional_square g
  obtain ⟨z,h,u⟩ := exceptional_class g p _ r.w e b
  exact ⟨p,z,r,h,u⟩
end

end
end EPI.Incidence.Coble.NormalPencil
