import EPIPaperICommonMotionBlowupJacobian094
import EPIPaperICommonMotionLogGenerator094

/-! I 2.6. The blowup differential at a centre and off the exceptional locus. -/

namespace EPI.Incidence.PlaneMotion
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open EPI.Incidence.NormalDirections.Tangent
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open CategoryTheory.Limits
open scoped AlgebraicGeometry Classical
universe u
variable {X Y : Scheme.{u}}
open EPI.Incidence.NormalDirections
open TauCeti.AlgebraicGeometry

section
/-! Paper I, Proposition 2.6. The actual differential on pulled-back parameter germs. -/
variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
  [Y.Over (Spec (.of K))] (π : X ⟶ Y) [π.IsOver (Spec (.of K))] (x : X)

abbrev baseForms : X.Modules := (Scheme.Modules.pullback π).obj (Y.relativeDifferentials K)

def downForm (w : Y.presheaf.stalk (π x)) : (baseForms K π).presheaf.stalk x :=
  pullGerm π x (Y.relativeDifferentials K) (infinitesimal (π x) K w)

theorem downForm_apply (w : Y.presheaf.stalk (π x)) :
    (cotangentMap K π).stalkₗ x (downForm K π x w) =
      infinitesimal x K (π.stalkMap x w) := by
  obtain ⟨U,h,s,rfl⟩ := Y.presheaf.exists_germ_eq w
  have t := cotangentMap_app_pullbackSections_d K π U s
  unfold downForm
  rw [infinitesimal_germ]
  refine (congrArg ((cotangentMap K π).stalkₗ x) (pullGerm_section π x
    (Y.relativeDifferentials K) U h ((Y.universalDerivation K).d s))).trans ?_
  refine ((cotangentMap K π).stalkₗ_germ (π ⁻¹ᵁ U) x h
    (π.pullbackSections (Y.relativeDifferentials K) U ((Y.universalDerivation K).d s))).trans ?_
  refine (congrArg ((X.relativeDifferentials K).presheaf.germ (π ⁻¹ᵁ U) x h) t).trans ?_
  exact (infinitesimal_germ x K (π ⁻¹ᵁ U) h (π.app U s)).symm.trans
    (congrArg (infinitesimal x K) (π.germ_stalkMap_apply U x h s).symm)

theorem d_mul (s t : X.presheaf.stalk x) :
    infinitesimal x K (t*s) =
      t • infinitesimal x K s + s • infinitesimal x K t := by
  unfold infinitesimal
  rw [Derivation.leibniz,map_add,_root_.map_smul,_root_.map_smul]

theorem d_regular [IsIntegral X] (s : X.presheaf.stalk x)
    (h : infinitesimal x K s ≠ 0) : IsLeftRegular s := by
  have z : s ≠ 0 := by
    rintro rfl
    exact h (by simp [infinitesimal])
  exact fun _ _ e => mul_left_cancel₀ z e
end

section
/-! Paper I, Proposition 2.6. From the blowup chart on local functions to the Jacobian on sheaves. -/
variable (K : Type u) [Field K] [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  (π : X ⟶ Y) [π.IsOver (Spec (.of K))] {ι : Type*} (E : ι → X.IdealSheafData)
  (a : axesOn E (baseForms K π)) (i : ι) (y : (E i).subscheme)

/-- A chart of a blowup at distinct points. The input is the
coordinate formula for the morphism on local functions. There is no
condition on the Jacobian, the tangent sequence or its cohomology. -/
structure PointChart where
  unique : onlyThrough E i ((E i).subschemeι y)
  s : (E i).sheaf.presheaf.stalk ((E i).subschemeι y)
  generator : LocalGenerator (E i) ((E i).subschemeι y) s
  t : X.presheaf.stalk ((E i).subschemeι y)
  w : Fin 2 → Y.presheaf.stalk (π ((E i).subschemeι y))
  σ : Equiv.Perm (Fin 2)
  first : π.stalkMap ((E i).subschemeι y) (w (σ 0)) =
    equation (E i) _ s
  second : π.stalkMap ((E i).subschemeι y) (w (σ 1)) =
    t * equation (E i) _ s
  base : Module.Basis (Fin 2) (X.presheaf.stalk ((E i).subschemeι y))
    ((baseForms K π).presheaf.stalk ((E i).subschemeι y))
  top : Module.Basis (Fin 2) (X.presheaf.stalk ((E i).subschemeι y))
    ((X.relativeDifferentials K).presheaf.stalk ((E i).subschemeι y))
  base_eq : ∀ k, base k = downForm K π _ (w k)
  dx : infinitesimal _ K (equation (E i) _ s) = top 0
  dt : infinitesimal _ K t = top 1
  axes : chosenAxes E i y a base

variable (p : PointChart K π E a i y)

theorem jacobian_first :
    (cotangentMap K π).stalkₗ ((E i).subschemeι y) (p.base (p.σ 0)) = p.top 0 := by
  rw [p.base_eq,downForm_apply,p.first,p.dx]

theorem jacobian_second :
    (cotangentMap K π).stalkₗ ((E i).subschemeι y) (p.base (p.σ 1)) =
      p.t • p.top 0 + equation (E i) _ p.s • p.top 1 := by
  rw [p.base_eq,downForm_apply,p.second,d_mul,p.dx,p.dt]
end

section
/-! Paper I, Proposition 2.6. Exactness of the logarithmic presentation at every point over a centre. -/
variable (K : Type u) [Field K] [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  (π : X ⟶ Y) [π.IsOver (Spec (.of K))] {ι : Type*} (E : ι → X.IdealSheafData)
  (a : axesOn E (baseForms K π)) (i : ι) (y : (E i).subscheme)
variable [(baseForms K π).IsFinitePresentation]
  [(X.relativeDifferentials K).IsFinitePresentation]
  (p : PointChart K π E a i y)

include p in
theorem point_injective [IsIntegral X] :
    Function.Injective ((transposeMap (cotangentMap K π)).stalkₗ ((E i).subschemeι y)) := by
  refine transpose_chart_injective _ _ p.base p.top p.σ (equation (E i) _ p.s) p.t
    (jacobian_first K π E a i y p) (jacobian_second K π E a i y p) ?_
  exact d_regular K _ _ (p.dx.symm ▸ p.top.ne_zero 0)

variable [Fintype ι] [HasBiproduct (slots E)] [HasBiproduct (branches E)]
  [∀ j, (conormal (E j)).IsFinitePresentation]
  [∀ j, (conormal (E j)).IsQuasicoherent]
  [∀ j, ((Scheme.Modules.pullback (E j).subschemeι).obj (baseForms K π)).IsFinitePresentation]

include p in
theorem point_kernel (v : (functional (baseForms K π)).presheaf.stalk ((E i).subschemeι y)) :
    (sample E a).stalkₗ ((E i).subschemeι y) v = 0 ↔
      ∃ u : (logTangent K E).presheaf.stalk ((E i).subschemeι y),
        ((logSequence K E).f ≫ transposeMap (cotangentMap K π)).stalkₗ
          ((E i).subschemeι y) u = v := by
  let x := (E i).subschemeι y
  have e (w : (tangent K X).presheaf.stalk x) :
      (∃ t : (logTangent K E).presheaf.stalk x, (logSequence K E).f.stalkₗ x t = w) ↔
        equation (E i) x p.s ∣ dualAt (X.relativeDifferentials K) x w (p.top 0) := by
    rw [← p.dx]
    exact log_at_one K E i y p.unique p.generator w
  rw [sample_zero_iff E i y a p.base p.unique p.axes,
    generator_ideal (E i) _ p.generator]
  simp only [Ideal.mem_span_singleton]
  have t := transpose_chart_log _ _ p.base p.top p.σ (equation (E i) x p.s) p.t
    (jacobian_first K π E a i y p) (jacobian_second K π E a i y p) v
  refine t.symm.trans ?_
  constructor
  · rintro ⟨w,d,h⟩
    obtain ⟨u,rfl⟩ := (e w).mpr d
    refine ⟨u,?_⟩
    exact (LinearMap.congr_fun (Hom.stalkₗ_comp (logSequence K E).f
      (transposeMap (cotangentMap K π)) x) u).trans h
  · rintro ⟨u,rfl⟩
    refine ⟨(logSequence K E).f.stalkₗ x u,(e _).mp ⟨u,rfl⟩,?_⟩
    exact (LinearMap.congr_fun (Hom.stalkₗ_comp (logSequence K E).f
      (transposeMap (cotangentMap K π)) x) u).symm
end

section
/-! Paper I, Proposition 2.6. Away from all exceptional curves, restriction of the differential is invertible. -/
variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
  [Y.Over (Spec (.of K))] (π : X ⟶ Y) [π.IsOver (Spec (.of K))] (x : X)

def openAt : Prop :=
  ∃ (U : X.Opens), x ∈ U ∧ IsOpenImmersion (U.ι ≫ π)

theorem open_differential (h : openAt π x) :
    Function.Bijective ((cotangentMap K π).stalkₗ x) := by
  obtain ⟨U,hx,j⟩ := h
  have e : (Scheme.Modules.pullback U.ι).map (cotangentMap K π) =
      (Scheme.Modules.pullbackComp U.ι π).hom.app (Y.relativeDifferentials K) ≫
        cotangentMap K (U.ι ≫ π) ≫ inv (cotangentMap K U.ι) := by
    rw [cotangentMap_comp,Category.assoc,Iso.hom_inv_id_app_assoc,Category.assoc,
      IsIso.hom_inv_id,Category.comp_id]
  have t : IsIso ((Scheme.Modules.pullback U.ι).map (cotangentMap K π)) := by
    rw [e]
    infer_instance
  have eq : (restrictFunctor U.ι).map (cotangentMap K π) =
      (restrictFunctorIsoPullback U.ι).hom.app (baseForms K π) ≫
      (Scheme.Modules.pullback U.ι).map (cotangentMap K π) ≫
      (restrictFunctorIsoPullback U.ι).inv.app (X.relativeDifferentials K) := by
    rw [← NatTrans.naturality_assoc,Iso.hom_inv_id_app,Category.comp_id]
  have : IsIso ((restrictFunctor U.ι).map (cotangentMap K π)) := by
    rw [eq]
    infer_instance
  exact Hom.stalkₗ_bijective_of_isIso_restrictFunctor_map U.ι (cotangentMap K π)
    (by simpa using hx)

variable {ι : Type*} [Fintype ι] (E : ι → X.IdealSheafData)
  [HasBiproduct (branches E)]

theorem log_away (h : ∀ i, x ∉ Set.range (E i).subschemeι) :
    Function.Surjective ((logSequence K E).f.stalkₗ x) := by
  have ex : Function.Exact ((logSequence K E).f.stalkₗ x)
      ((normalSum K E).stalkₗ x) :=
    exact_stalkₗ_of_exact (ShortComplex.kernelSequence_exact (normalSum K E)) x
  intro t
  apply (ex t).mp
  exact biproduct_stalk_ext (branches E) x _ _ fun j =>
    (outside (E j).subschemeι (normal (E j)) x (h j)).elim _ _
end

end
end EPI.Incidence.PlaneMotion
