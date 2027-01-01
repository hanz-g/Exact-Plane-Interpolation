import EPIPaperICommonNormalChartPolar093

/-! Paper I, Section 2. The polarized blow-up chart implies the product for nested Cartier embeddings. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass projectiveLine)
open TauCeti.AlgebraicGeometry.LineBundleClass
open Scheme.IdealSheafData RingTheory.Sequence
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {X Y T S : Scheme.{u}}

section
/-! The affine Rees fibre is a projective line with the required sign of the twist. -/
variable (g : Y ⟶ X) (U : X.affineOpens)

theorem blowup_polarised {a b : Γ(X,U.val)} (h : IsWeaklyRegular Γ(X,U.val) [a,b])
    (u : Ideal.ofList [a,b] = g.ker.ideal U) :
    ∃ i : projectiveLine (chartRing g U) ⟶ g.ker.blowup,
      IsPullback i (projectiveLine (chartRing g U) ↘ Spec (.of (chartRing g U)))
        g.ker.blowupToBase (chartQuotient g U ≫ U.property.fromSpec) ∧
      LineBundleClass.pullback i (mk (excMinus g.ker)) =
        projectiveLine.twistingSheafClass (chartRing g U) 1 := by
  refine ⟨_,g.ker.isPullback_blowupChart_projectiveLine U.property h u,?_⟩
  rw [projectiveLine.twistingSheafClass_eq_mk,LineBundleClass.pullback_mk,mk_eq_mk_iff,
    ← Category.assoc]
  exact ⟨g.ker.blowupChartPullbackExceptionalIdealIsoTwistingSheaf U.property h u⟩
end

section
/-! Pass from the ambient blow-up chart to the actual exceptional divisor. -/
variable (g : Y ⟶ X) [IsClosedImmersion g] {p : (excIdeal g).subscheme ⟶ Y}
    (sq : IsPullback p (excIdeal g).subschemeι g g.ker.blowupToBase)
include sq

theorem exceptional_polar_chart {x : Y} {U : X.affineOpens} (hx : g x ∈ U.val)
    {a b : Γ(X,U.val)} (h : IsWeaklyRegular Γ(X,U.val) [a,b])
    (u : Ideal.ofList [a,b] = g.ker.ideal U) :
    HasPolarChart p (LineBundleClass.pullback (excIdeal g).subschemeι (mk (excMinus g.ker))) x := by
  obtain ⟨c,hc,e,t⟩ := centre_chart g U hx
  obtain ⟨i,k,v⟩ := blowup_polarised g U h u
  rw [t] at k
  let w := projectiveLine (chartRing g U) ↘ Spec (.of (chartRing g U))
  have l : i ≫ g.ker.blowupToBase = (w ≫ c) ≫ g := k.w.trans (Category.assoc _ _ _).symm
  let j := sq.flip.lift i (w ≫ c) l
  have f : j ≫ (excIdeal g).subschemeι = i := sq.flip.lift_fst _ _ _
  have s : j ≫ p = w ≫ c := sq.flip.lift_snd _ _ _
  refine ⟨chartRing g U,inferInstance,c,hc,e,j,IsPullback.of_right ?_ s sq.flip,?_⟩
  · rw [f]; exact k
  · rw [LineBundleClass.pullback_comp,f,v]
end

section
/-! The exceptional projection and the chosen pencil recover a product. -/
variable (i : T ⟶ Y) [IsClosedImmersion i] (j : Y ⟶ X) [IsClosedImmersion j]
    {p : (excIdeal (i ≫ j)).subscheme ⟶ T}
    (sq : IsPullback p (excIdeal (i ≫ j)).subschemeι (i ≫ j) (i ≫ j).ker.blowupToBase)
include sq

/-- Criterion for two nested Cartier embeddings. This uses the actual
maps out of the exceptional scheme, no chosen global product coordinates. -/
theorem nested_product [IsLocallyNoetherian X]
    (hi : i.ker.IsEffectiveCartier) (hj : j.ker.IsEffectiveCartier)
    (z : (excIdeal (i ≫ j)).subscheme ⟶ fibreLine K) (s : T ⟶ Spec (.of K))
    (w : z ≫ fibreBase K = p ≫ s) (L : LineBundleClass T)
    (h : LineBundleClass.pullback (excIdeal (i ≫ j)).subschemeι (mk (excMinus (i ≫ j).ker)) =
      LineBundleClass.pullback p L * LineBundleClass.pullback z (mk (fibreTwist K 1))) :
    IsPullback p z s (fibreBase K) := by
  let M := LineBundleClass.pullback (excIdeal (i ≫ j)).subschemeι (mk (excMinus (i ≫ j).ker))
  have a : ∀ x : T, HasPolarChart p M x := by
    intro x
    obtain ⟨U,hx,b,c,e,u⟩ := nested_pair j i hi hj (i x)
    exact exceptional_polar_chart (i ≫ j) sq (U:=U) hx e u
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (i ≫ j)
  have : Flat p := flat_of_polar_charts a
  have : IsProper p := MorphismProperty.of_isPullback sq.flip
    (inferInstance : IsProper (i ≫ j).ker.blowupToBase)
  exact product_by_degree p z s w M L h (fun x => (a x).polar)
end

end
end EPI.Incidence.Coble.NormalPencil
