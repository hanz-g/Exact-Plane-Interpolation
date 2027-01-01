import EPIPaperIOriginalChartZeroAffineReesConsumer

/-! The whole original X₀ open, enough for injectivity in H⁰, uses the
already checked ambient Γ square and no proper or AwayFromCenter import. -/
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalX0StructureTopFromSquare

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.NativeScheme.SectionReadback (top_le_preimage_originalOpen)
open EPIPaperI.OriginalChartZeroAffineReesConsumer

universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem originalOpenCoefficient_bijective
    (K : Type u) [Field K] : Function.Bijective (originalOpenCoefficient (K := K)) := by
  let U := originalOpen K
  let φ := parameterization K
  let _ : IsOpenImmersion φ := by
    change IsOpenImmersion (parameterization K)
    rw [parameterization_eq_inv_comp_ι K]
    infer_instance
  have hRange : φ.opensRange = U := by
    apply TopologicalSpace.Opens.ext
    change Set.range φ = (U : Set (originalPlane K))
    have h : Set.range φ = Set.range ((originalX₀ChartIso K).inv ≫ U.ι) :=
      congrArg (fun f : affinePlane K ⟶ originalPlane K => Set.range f) (parameterization_eq_inv_comp_ι K)
    exact h.trans (congrArg (fun V : (originalPlane K).Opens => (V : Set (originalPlane K)))
      ((Scheme.Hom.opensRange_comp_of_isIso (originalX₀ChartIso K).inv U.ι).trans U.opensRange_ι))
  let hj := top_le_preimage_originalOpen K
  let j : (⊤ : (affinePlane K).Opens) ⟶ φ ⁻¹ᵁ U := homOfLE hj
  have hFull : φ ⁻¹ᵁ U = ⊤ := top_unique hj
  have hjEq : j = eqToHom hFull.symm := Subsingleton.elim _ _
  let _ : IsIso (φ.app U) := φ.isIso_app U hRange.ge
  let _ : IsIso ((affinePlane K).presheaf.map j.op) := by
    rw [hjEq, eqToHom_op]
    exact Functor.map_isIso _ _
  let _ : IsIso (φ.appLE U ⊤ hj) := by
    change IsIso (φ.app U ≫ (affinePlane K).presheaf.map j.op)
    infer_instance
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).hom).comp
    (ConcreteCategory.bijective_of_isIso (φ.appLE U ⊤ hj))

theorem original_structure_app_isIso_on_whole_X₀_from_marked_square
    {K : Type u} [Field K] {ι : Type v} [Fintype ι] {Y : Scheme.{u}}
    (π : Y ⟶ originalPlane K) (p : ι → K × K)
    (e : (preimage₀ π).toScheme ≅ affineRees p)
    (hπ : affineIntoOriginal π p e ≫ π = affineπ p ≫ parameterization K) :
    IsIso (π.app (originalOpen K)) := by
  let U := originalOpen K
  let f := (π.app U).hom
  let g := (chartΓIso π p e).hom.hom
  let c := EPI.ChartExtension.coefficient (EPI.MarkedCenter.center p)
  have hCoeff : Function.Bijective c := EPI.MarkedCenter.center_bijective p
  have hg : Function.Bijective g := ConcreteCategory.bijective_of_isIso (chartΓIso π p e).hom
  have hFun : g ∘ f = c ∘ originalOpenCoefficient := funext (ambient_square π p e hπ)
  have hBoth : Function.Bijective (g ∘ f) :=
    Eq.mpr (congrArg (fun h => Function.Bijective h) hFun)
      (hCoeff.comp (originalOpenCoefficient_bijective K))
  apply (ConcreteCategory.isIso_iff_bijective (π.app U)).2
  exact ⟨fun _ _ h => hBoth.1 (congrArg g h), fun b => by
    obtain ⟨a, ha⟩ := hBoth.2 (g b)
    exact ⟨a, hg.1 ha⟩⟩

end EPIPaperI.OriginalX0StructureTopFromSquare
