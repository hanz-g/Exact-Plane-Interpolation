import EPIPaperICommonApplicationMarkedZeroIso

/-! A degree-one geometric line and a single closed zero lift the original cut, with its actual rational mark on the chosen geometric fibre. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open ActualSecondGeometry
universe u
attribute [local instance 2100] Field.toCommRing
variable {K L : Type u} [Field K] [Field L] [Algebra (FractionRing (PowerSeries K)) L]
    {Y Z X X₀ : Scheme.{u}}
local notation "R₀" => PowerSeries K
local notation "g₀" => Spec.map (CommRingCat.ofHom (RingHom.comp (algebraMap (FractionRing (PowerSeries K)) L)
  (algebraMap (PowerSeries K) (FractionRing (PowerSeries K)))))
variable {π : Y ⟶ Spec (.of (PowerSeries K))}
    {i : X₀ ⟶ Y} {u : X₀ ⟶ Spec (.of K)}
    {q : X ⟶ Y} [X.Over (Spec (.of L))]
    (h₀ : IsPullback i u π (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K))))) (hη : IsPullback q (X ↘ Spec (.of L)) π (Spec.map (CommRingCat.ofHom (RingHom.comp (algebraMap (FractionRing (PowerSeries K)) L)
  (algebraMap (PowerSeries K) (FractionRing (PowerSeries K)))))))
open TauCeti.AlgebraicGeometry
open BinaryFrame Branch
variable [IsProper π] [IsIntegral X] [IsProper (X ↘ Spec (.of L))]
    [RelativeDimensionLE 1 (X ↘ Spec (.of L))]
    {M : InvertibleSheaf Y} {E : InvertibleSheaf X}
    (j : (Scheme.Modules.pullback q).obj M.obj ≅ E.obj) {z : Γ(M.obj,⊤)}

include h₀ hη in
theorem lift_geometric_mark (hd : E.eulerDegree L = 1)
    (nz : q.pullbackSections M.obj ⊤ z ≠ 0)
    (hc : IsIso (((M.zeroIdealSheaf z).comap i).subschemeι ≫ u)) :
    pullVia q j z ≠ 0 ∧
      ∃ Q : Spec (.of R₀) ⟶ Y, Q ≫ π = 𝟙 _ ∧ Q.ker = M.zeroIdealSheaf z ∧
        ∃ r : RationalSection L (E.zeroIdealSheaf (pullVia q j z)),
          r.x (IsLocalRing.closedPoint L) ∉ E.obj.nonvanishingLocus (pullVia q j z) ∧
          r.x ≫ q = g₀ ≫ Q := by
  have n : pullVia q j z ≠ 0 := fun h => nz
    ((ConcreteCategory.bijective_of_isIso (j.hom.app ⊤)).injective
      (h.trans (map_zero (j.hom.app ⊤).hom).symm))
  have a := transported_cut (M:=M) (E:=E) q j z
  obtain ⟨r,h⟩ := degree_one_point hd n
  have e := rational_cut_iso r
  rw [a] at e
  obtain ⟨Q,b,k⟩ := lift_zero_point h₀ hη (M.zeroIdealSheaf z) hc e
  exact ⟨n,Q,b,k,r,h,mark_over_section b k hη.w r.base (a.symm.trans r.cut).le⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
