import EPIPaperICommonMotionVelocity094
import EPIPaperICommonMotionGlobalBoundary094
import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

/-! I 2.6. Constant velocities on exceptional components and normalization of the parameter. -/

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
open EPI.ExtRow

section
/-! Paper I, Proposition 2.6. Velocities on complete integral curves. -/
variable (g : Y ⟶ X) (q : unitLine X ⟶ imageOfUnit g)

/-- Reading the unit on a direct image commutes with taking its germ. -/
theorem global_velocity (y : Y) :
    readUnit g y (q.stalkₗ (g y) (unitStalkLinearEquiv (g y) 1)) =
      Y.presheaf.germ ⊤ y trivial
        ((trivialToUnit Y).hom.app ⊤ (q.app ⊤ (1 : Γ(X,⊤)))) := by
  have e : unitStalkLinearEquiv (g y) 1 =
      (unitLine X).presheaf.germ ⊤ (g y) trivial (1 : Γ(X,⊤)) := by
    exact (unitStalkLinearEquiv (g y)).eq_symm_apply.mp
      ((unitStalkLinearEquiv_symm_germ (g y) ⊤ trivial 1).trans (map_one _)).symm
  have d := directStalk_germ g (InvertibleSheaf.trivial Y).obj y ⊤ trivial (q.app ⊤ (1 : Γ(X,⊤)))
  have l := (congrArg (q.stalkₗ (g y)) e).trans (q.stalkₗ_germ ⊤ (g y) trivial (1 : Γ(X,⊤)))
  refine (congrArg (readUnit g y) l).trans ?_
  refine (readUnit_apply g y _).trans ?_
  refine (congrArg (fun z => (unitStalkLinearEquiv y).symm
    ((trivialToUnit Y).hom.stalkₗ y z)) d).trans ?_
  refine (congrArg (unitStalkLinearEquiv y).symm
    ((trivialToUnit Y).hom.stalkₗ_germ ⊤ y trivial (q.app ⊤ (1 : Γ(X,⊤))))).trans ?_
  exact unitStalkLinearEquiv_symm_germ y ⊤ trivial _

variable (K : Type u) [Field K]
/-- Proper geometrically integral exceptional curves have only
constant velocities. No rational base point needs to be chosen. -/
theorem constant_velocity [Y.Over (Spec (.of K))]
    [UniversallyClosed (Y ↘ Spec (.of K))] [GeometricallyIntegral (Y ↘ Spec (.of K))] :
    ∃ c : K, ∀ y : Y, readUnit g y (q.stalkₗ (g y) (unitStalkLinearEquiv (g y) 1)) =
      algebraMap K (Y.presheaf.stalk y) c := by
  obtain ⟨c,hc⟩ := ((finrank_cohomology_zero_trivial_eq_one_iff_bijective K (X:=Y)).mp
    (finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral K)).2
      ((trivialToUnit Y).hom.app ⊤ (q.app ⊤ (1 : Γ(X,⊤))))
  refine ⟨c,fun y => ?_⟩
  rw [global_velocity,Scheme.algebraMap_stalk_eq_baseRingToStalk,Scheme.baseRingToStalk_apply,hc]
end

section
/-! Paper I, Proposition 2.6. Translation vectors along all exceptional components. -/
variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
  {ι : Type*} (E : ι → X.IdealSheafData) [HasBiproduct (slots E)]

def hasVelocity (v : unitLine X ⟶ ⨁ (slots E)) (c : ι → Fin 2 → K) : Prop :=
  ∀ (i : ι) (k : Fin 2) (y : (E i).subscheme),
    slotValue E (i,k) y (v.stalkₗ ((E i).subschemeι y) (unitStalkLinearEquiv _ 1)) =
      algebraMap K ((E i).subscheme.presheaf.stalk y) (c i k)

theorem velocity_exists [∀ i, UniversallyClosed ((E i).subscheme ↘ Spec (.of K))]
    [∀ i, GeometricallyIntegral ((E i).subscheme ↘ Spec (.of K))]
    (v : unitLine X ⟶ ⨁ (slots E)) : ∃ c, hasVelocity K E v c := by
  have h := fun (i : ι) (k : Fin 2) => constant_velocity (E i).subschemeι
    (v ≫ biproduct.π (slots E) (i,k)) K
  choose c hc using h
  refine ⟨c,fun i k y => ?_⟩
  let x := (E i).subschemeι y
  let z := unitStalkLinearEquiv x 1
  refine Eq.trans ?_ (hc i k y)
  exact congrArg (readUnit (E i).subschemeι y)
    (LinearMap.congr_fun (Hom.stalkₗ_comp v (biproduct.π (slots E) (i,k)) x) z).symm
end

section
/-! Paper I, Proposition 2.6. Normalize local lifts of the parameter. -/
variable {T A V : X.Modules} (j : T ⟶ A) (r : A ⟶ V) (D : ExtRow T (unitLine X))
  (f : D.E ⟶ A) (w : unitLine X ⟶ A) (v : unitLine X ⟶ V)

/-- In the extension it suffices to test lifts of the constant one. -/
theorem normalized_motion (left : D.i ≫ f = j)
    (h : ∀ (x : X) (u : D.E.presheaf.stalk x),
      D.p.stalkₗ x u = unitStalkLinearEquiv x 1 → ∃ t : T.presheaf.stalk x,
        r.stalkₗ x (f.stalkₗ x u) + r.stalkₗ x (w.stalkₗ x (unitStalkLinearEquiv x 1)) =
          v.stalkₗ x (unitStalkLinearEquiv x 1) + r.stalkₗ x (j.stalkₗ x t)) :
    chartMotions j r D f w v := by
  intro x z
  have : Epi D.p := D.short.epi_g
  obtain ⟨u,hu⟩ := D.p.stalkₗ_surjective_of_epi x (unitStalkLinearEquiv x 1)
  obtain ⟨t,ht⟩ := h x u hu
  let : Module (X.presheaf.stalk x) ((unitLine X).presheaf.stalk x) :=
    inferInstanceAs (Module (X.presheaf.stalk x) ((unitLine X : X.Modules).presheaf.stalk x))
  let d := (unitStalkLinearEquiv x).symm (D.p.stalkₗ x z)
  have e : d • (unitStalkLinearEquiv x 1 : (unitLine X).presheaf.stalk x) = D.p.stalkₗ x z := by
    refine ((_root_.map_smul (unitStalkLinearEquiv x) d 1).symm).trans ?_
    rw [smul_eq_mul,mul_one]
    exact (unitStalkLinearEquiv x).apply_symm_apply _
  have h0 : D.p.stalkₗ x (z - d • u) = 0 := by
    rw [map_sub,_root_.map_smul,hu,e,sub_self]
  have ex : Function.Exact (D.i.stalkₗ x) (D.p.stalkₗ x) :=
    exact_stalkₗ_of_exact D.short.exact x
  obtain ⟨b,hb⟩ := (ex _).mp h0
  have eq : f.stalkₗ x (D.i.stalkₗ x b) = j.stalkₗ x b := by
    exact (LinearMap.congr_fun (Hom.stalkₗ_comp D.i f x) b).symm.trans
      (congrArg (fun k : T ⟶ A => k.stalkₗ x b) left)
  have z' : f.stalkₗ x z = j.stalkₗ x b + d • f.stalkₗ x u := by
    rw [hb,map_sub,_root_.map_smul] at eq
    exact sub_eq_iff_eq_add.mp eq
  refine ⟨b + d • t,?_⟩
  rw [z',← e]
  simp only [map_add,_root_.map_smul]
  rw [add_assoc,← smul_add,ht,smul_add]
  abel
end

section
/-! Paper I, Proposition 2.6. Local corrected velocities suffice. -/
variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
variable {ι : Type*} [Fintype ι] (E : ι → X.IdealSheafData) [HasBiproduct (slots E)]
variable {M : X.Modules} (a : axesOn E M) [M.IsFinitePresentation]
  [∀ j, ((Scheme.Modules.pullback (E j).subschemeι).obj M).IsFinitePresentation]
  {T : X.Modules} (j : T ⟶ functional M) (D : ExtRow T (unitLine X))
  (f : D.E ⟶ functional M) (w : unitLine X ⟶ functional M) (v : unitLine X ⟶ ⨁ (slots E))

/-- Sufficiency of the two corrected coordinate values at each
exceptional point. The correction from a global field is shared by
all curves. -/
theorem velocity_to_charts (left : D.i ≫ f = j)
    (c b : ι → Fin 2 → K) (hv : hasVelocity K E v c)
    (hw : hasVelocity K E (w ≫ sample E a) b)
    (test : ∀ (i : ι) (y : (E i).subscheme),
      let x := (E i).subschemeι y
      onlyThrough E i x ∧ ∃ B, chosenAxes E i y a B ∧
      ∀ u : D.E.presheaf.stalk x, D.p.stalkₗ x u = unitStalkLinearEquiv x 1 →
        ∃ t : T.presheaf.stalk x, ∀ k, dualAt M x (f.stalkₗ x u - j.stalkₗ x t) (B k) =
          algebraMap K (X.presheaf.stalk x) (c i k - b i k)) :
    chartMotions j (sample E a) D f w v := by
  apply normalized_motion _ _ _ _ _ _ left
  intro x u hu
  by_cases hx : ∃ i, x ∈ Set.range (E i).subschemeι
  · obtain ⟨i,y,rfl⟩ := hx
    let x := (E i).subschemeι y
    let z := unitStalkLinearEquiv x 1
    obtain ⟨h,B,g,H⟩ := test i y
    obtain ⟨t,ht⟩ := H u hu
    have m : (sample E a).stalkₗ x (f.stalkₗ x u - j.stalkₗ x t) =
        v.stalkₗ x z - (w ≫ sample E a).stalkₗ x z := by
      refine (sample_equal_iff E i y a B h g _ _).mpr fun k => ?_
      rw [ht,Scheme.Hom.stalkMap_algebraMap,map_sub,map_sub,hv i k y,hw i k y]
    rw [map_sub,Hom.stalkₗ_comp,LinearMap.comp_apply] at m
    exact ⟨t,sub_eq_sub_iff_add_eq_add.mp m⟩
  exact ⟨0,(no_slots E x (not_exists.mp hx)).elim _ _⟩
end

end
end EPI.Incidence.PlaneMotion
