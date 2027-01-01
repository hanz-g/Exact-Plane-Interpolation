import EPIPaperICommonNormalDirectionsLogExact094
import EPIPaperICommonMotionVelocity094

/-! I 2.6. Logarithmic tangent vectors on a single exceptional curve. -/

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
/-! Paper I, Proposition 2.6. Exact divisibility criterion for a logarithmic vector field. -/
variable (I : X.IdealSheafData)

theorem generator_span (U : X.Opens) (t : Γ(I.sheaf,U))
    (ht : Submodule.span Γ(X,U) {t} = ⊤) :
    I.sections U = Ideal.span (α := Γ(X,U)) {I.sheafι.app U t} := by
  refine le_antisymm (fun z hz => ?_)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (I.sheafι_app_mem U t)))
  obtain ⟨a,rfl⟩ := (show z ∈ Set.range (I.sheafι.app U).hom by
    rw [I.range_sheafι_app]
    exact hz)
  obtain ⟨u,rfl⟩ := Submodule.mem_span_singleton.mp
    (show a ∈ Submodule.span Γ(X,U) {t} by rw [ht]; exact Submodule.mem_top)
  exact (Ideal.mem_span_singleton (α := Γ(X,U)) (x := I.sheafι.app U (u • t))
    (y := I.sheafι.app U t)).mpr
    ⟨u, (Scheme.Modules.Hom.app_smul I.sheafι u t).trans (mul_comm u (I.sheafι.app U t))⟩

theorem generator_ideal (x : X) {s : I.sheaf.presheaf.stalk x}
    (h : LocalGenerator I x s) :
    I.stalkIdeal x = Ideal.span {equation I x s} := by
  obtain ⟨U,hx,t,hU,ht,rfl⟩ := h
  rw [I.stalkIdeal_eq_map ⟨U,hU⟩ x hx,← I.sections_eq_ideal,
    generator_span I U t ht,Ideal.map_span,equation_germ]
  exact congrArg Ideal.span (@Set.image_singleton Γ(X,U) _ (X.presheaf.germ U x hx).hom (I.sheafι.app U t))

variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
  [(X.relativeDifferentials K).IsFinitePresentation]
  [(conormal I).IsFinitePresentation] [(conormal I).IsQuasicoherent]

theorem normal_zero_generator (y : I.subscheme)
    {s : I.sheaf.presheaf.stalk (I.subschemeι y)}
    (hs : LocalGenerator I (I.subschemeι y) s)
    (v : (tangent K X).presheaf.stalk (I.subschemeι y)) :
    (normalMap K I).stalkₗ (I.subschemeι y) v = 0 ↔
      equation I _ s ∣ dualAt (X.relativeDifferentials K) _ v
        (infinitesimal _ K (equation I _ s)) := by
  have hk : RingHom.ker (I.subschemeι.stalkMap y).hom = I.stalkIdeal (I.subschemeι y) := by
    rw [Scheme.Hom.ker_stalkMap_of_isClosedImmersion,I.ker_subschemeι]
  rw [← Ideal.mem_span_singleton,← generator_ideal I _ hs,← hk,RingHom.mem_ker]
  constructor
  · intro h
    exact (normal_stalk K I y v s).symm.trans
      ((congrArg (fun t => normalValue I y t s) h).trans (zero_normalValue I y s))
  · intro h
    exact LocalGenerator.normal_injective I y hs
      ((normal_stalk K I y v s).trans (h.trans (zero_normalValue I y s).symm))
end

section
/-! Paper I, Proposition 2.6. Logarithmic tangent fields in the one exceptional chart. -/
variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
  {ι : Type*} [Fintype ι] (E : ι → X.IdealSheafData)
  [HasBiproduct (branches E)]
  [(X.relativeDifferentials K).IsFinitePresentation]
  [∀ i, (conormal (E i)).IsFinitePresentation]
  [∀ i, (conormal (E i)).IsQuasicoherent]

theorem log_at_one (i : ι) (y : (E i).subscheme)
    (unique : onlyThrough E i ((E i).subschemeι y))
    {s : (E i).sheaf.presheaf.stalk ((E i).subschemeι y)}
    (hs : LocalGenerator (E i) ((E i).subschemeι y) s)
    (v : (tangent K X).presheaf.stalk ((E i).subschemeι y)) :
    (∃ t : (logTangent K E).presheaf.stalk ((E i).subschemeι y),
      (logSequence K E).f.stalkₗ ((E i).subschemeι y) t = v) ↔
      equation (E i) _ s ∣ dualAt (X.relativeDifferentials K) _ v
        (infinitesimal _ K (equation (E i) _ s)) := by
  let x := (E i).subschemeι y
  have ex : Function.Exact ((logSequence K E).f.stalkₗ x)
      ((normalSum K E).stalkₗ x) :=
    exact_stalkₗ_of_exact (ShortComplex.kernelSequence_exact (normalSum K E)) x
  have comp (j : ι) : (biproduct.π (branches E) j).stalkₗ x
      ((normalSum K E).stalkₗ x v) = (normalMap K (E j)).stalkₗ x v := by
    change ((biproduct.π (branches E) j).stalkₗ x ∘ₗ (normalSum K E).stalkₗ x) v = _
    rw [← Hom.stalkₗ_comp,normalSum_component]
  refine (ex v).symm.trans ?_
  rw [← normal_zero_generator (E i) K y hs]
  constructor
  · intro h
    exact (comp i).symm.trans ((congrArg ((biproduct.π (branches E) i).stalkₗ x) h).trans
      (map_zero _))
  · intro h
    apply biproduct_stalk_ext (branches E)
    intro j
    by_cases hj : x ∈ Set.range (E j).subschemeι
    · obtain rfl := unique j hj
      rw [comp,map_zero]
      exact h
    exact (outside (E j).subschemeι (normal (E j)) x hj).elim _ _
end

end
end EPI.Incidence.PlaneMotion
