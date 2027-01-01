import BiranIISeparatedAxis
import BiranIIReesPair
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-! Choose actual smooth-presentation parameters, not arbitrary abstract basis vectors.
Coordinate differentiation and two-chart descent on a standard smooth affine surface. -/
namespace BiranII
open Algebra Module
noncomputable section
universe u v w
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]

theorem presentation_coordinate_derivatives {ι : Type v} {σ : Type w} [Finite σ]
    (P : SubmersivePresentation K A ι σ) (j : ((Set.range P.map)ᶜ : Set ι)) :
    ∃ D : Module.End K A, derivationRule D ∧ D (P.val j) = 1 ∧
      ∀ i : ((Set.range P.map)ᶜ : Set ι), i ≠ j → D (P.val i) = 0 := by
  classical
  let d := (P.basisKaehler.coord j).compDer (KaehlerDifferential.D K A)
  refine ⟨d.toLinearMap, ?_, ?_⟩
  · intro a b
    change d (a*b) = d a*b + a*d b
    rw [d.leibniz]; simp only [smul_eq_mul]; ring
  · have ev (i : ((Set.range P.map)ᶜ : Set ι)) : d (P.val i) = if i = j then 1 else 0 := by
      change P.basisKaehler.coord j (KaehlerDifferential.D K A (P.val i)) = _
      rw [← P.basisKaehler_apply i, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
    refine ⟨?_, ?_⟩
    · change d (P.val j) = 1
      simpa using ev j
    · intro i hij
      change d (P.val i) = 0
      simpa [hij] using ev i

theorem standard_smooth_center_has_pair [CharZero K] [IsDomain A]
    [Algebra.IsStandardSmoothOfRelativeDimension 2 K A] (p : A →ₐ[K] K) :
    hasChartPair (atPoint p) := by
  classical
  have : Algebra.IsStandardSmooth K A := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 2
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨ι,σ,hσ,hι,P,hDim⟩ := (inferInstance : Algebra.IsStandardSmoothOfRelativeDimension 2 K A).out
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite σ
  have card : Fintype.card ((Set.range P.map)ᶜ : Set ι) = 2 := by
    simpa only [Fintype.card_compl_set, Set.card_range_of_injective P.map_inj,
      Algebra.Presentation.dimension, Nat.card_eq_fintype_card] using hDim
  let e := Fintype.equivFinOfCardEq card
  let i := e.symm 0
  let j := e.symm 1
  have hij : i ≠ j := fun h => (by decide : (0 : Fin 2) ≠ 1) (e.symm.injective h)
  obtain ⟨Y,hY,hy,hyn⟩ := presentation_coordinate_derivatives P j
  obtain ⟨X,hX,hx,_⟩ := presentation_coordinate_derivatives P i
  have cen (D : Module.End K A) (hd : derivationRule D) (z : A) :
      D (centerFun p z) = D z := by rw [centerFun,map_sub,derivation_constant _ hd,sub_zero]
  let f := centerFun p (P.val i)
  let g := centerFun p (P.val j)
  have hxf : X f = 1 := (cen X hX _).trans hx
  have hyf : Y f = 0 := (cen Y hY _).trans (hyn i hij)
  have hyg : Y g = 1 := (cen Y hY _).trans hy
  have nz {b : A} (D : Module.End K A) (h : D b = 1) : b ≠ 0 := fun hb => by
    rw [hb,map_zero] at h
    exact zero_ne_one h
  exact ⟨f,center_mem p _, g,center_mem p _,nz X hxf,nz Y hyg,
    separated_axes_dvd Y hY f g hyf hyg⟩

theorem standard_smooth_rees_fraction_descent [CharZero K] [IsDomain A]
    [Algebra.IsStandardSmoothOfRelativeDimension 2 K A] (p : A →ₐ[K] K)
    {L : Type*} [Field L] [Algebra A L] [IsFractionRing A L] (z : L)
    (hz : ∀ f ∈ atPoint p, f ≠ 0 → z ∈ reesChart (atPoint p) f L) :
    ∃! t : A, algebraMap A L t = z :=
  rees_fraction_descent (standard_smooth_center_has_pair p) z hz

theorem standard_smooth_two_charts [CharZero K] [IsDomain A]
    [Algebra.IsStandardSmoothOfRelativeDimension 2 K A] (p : A →ₐ[K] K) :
    ∃ f ∈ atPoint p, ∃ g ∈ atPoint p, f ≠ 0 ∧ g ≠ 0 ∧
      ∀ z : FractionRing A, z ∈ reesChart (atPoint p) f (FractionRing A) →
        z ∈ reesChart (atPoint p) g (FractionRing A) →
          ∃! a : A, algebraMap A (FractionRing A) a = z := by
  obtain ⟨f,hf,g,hg,fn,gn,reg⟩ := standard_smooth_center_has_pair p
  refine ⟨f,hf,g,hg,fn,gn,?_⟩
  intro z zf zg
  obtain ⟨m,a,_,ha⟩ := chart_fraction (atPoint p) f hf fn zf
  obtain ⟨n,b,_,hb⟩ := chart_fraction (atPoint p) g hg gn zg
  exact fraction_pair_descent fn reg z m n a b ha hb

end
end BiranII
