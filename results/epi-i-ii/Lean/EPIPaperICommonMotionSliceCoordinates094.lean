import EPIPaperICommonMotionParameterForms094
import EPIPaperICommonNestedLocalDirections094
import EPIPaperICommonMotionOneFamily094

/-! I 2.6. Reading the local displacements in the cotangent space of the marked base. -/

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
open EPI.Incidence.NormalDirections.Nested
variable {Z : Scheme.{u}}
open EPI.ExtRow.Thickening
open IsLocalRing
variable {U : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. Compatibility of the total and directed incidence equations. -/
variable (j : X ⟶ U) (l : U ⟶ Z) (G : Z ⟶ Y)
  {r : X ⟶ Z} {π : X ⟶ Y} (h : j ≫ l = r)
  (hg : r ≫ G = π) (hg' : j ≫ l ≫ G = π) (x : X)

/-- Pulling a local blowdown coordinate through the total family
agrees with pulling it through the directed family. -/
theorem totalGerm_comp (w : Y.presheaf.stalk (π x)) :
    totalGerm j l h x (totalGerm r G hg x w) = totalGerm j (l ≫ G) hg' x w := by
  subst π
  subst r
  obtain ⟨V,z,v,rfl⟩ := Y.presheaf.exists_germ_eq w
  refine (congrArg (l.stalkMap (j x)) (G.germ_stalkMap_apply V (l (j x)) z v)).trans ?_
  exact (l.germ_stalkMap_apply (G ⁻¹ᵁ V) (j x) z (G.app V v)).trans
    ((l ≫ G).germ_stalkMap_apply V (j x) z v).symm

theorem totalGerm_scalar (d : Γ(Z,⊤)) :
    totalGerm j l h x (scalarGerm (r x) d) =
      scalarGerm (j x) (l.appTop d) := by
  subst r
  exact l.germ_stalkMap_apply ⊤ (j x) trivial d

theorem scalarGerm_mul (y : Y) (c e : Γ(Y,⊤)) :
    scalarGerm y (c*e) = scalarGerm y c * scalarGerm y e :=
  map_mul (Y.presheaf.germ ⊤ y trivial).hom c e
end

section
/-! Paper I, Proposition 2.6. Coordinates in the local base give the specified dual velocities. -/
variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
  (g : X ⟶ Spec (.of (DualNumber K)))

theorem parameter_constant (w : X ↘ Spec (.of K) = g ≫ dualBase K) (c : K) :
    baseScalar g (algebraMap K (DualNumber K) c) = baseRingToGlobalSections K X c := by
  change _ = ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop) c
  rw [w,Scheme.Hom.comp_appTop,← Category.assoc]
  unfold dualBase
  rw [← Scheme.ΓSpecIso_inv_naturality]
  rfl

theorem parameter_scalarGerm (w : X ↘ Spec (.of K) = g ≫ dualBase K)
    (c : K) (x : X) :
    scalarGerm x (baseScalar g (algebraMap K (DualNumber K) c) * parameterOn K g) =
      algebraMap K (X.presheaf.stalk x) c * scalarGerm x (parameterOn K g) := by
  rw [scalarGerm_mul,parameter_constant K g w,Scheme.algebraMap_stalk_eq_baseRingToStalk,
    Scheme.baseRingToStalk_apply]
  rfl

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  [(Spec (.of R)).Over (Spec (.of (ResidueField R)))]
  (s : ResidueField R →+* R) (hs : Function.RightInverse s (residue R))
  (base : (Spec (.of R)) ↘ Spec (.of (ResidueField R)) = Spec.map (CommRingCat.ofHom s))
  (p : Z ⟶ Spec (.of R))
  (v : Module.Dual (ResidueField R) (CotangentSpace R))

/-- Read the pullback of each coordinate function on the marked
base as an equality in the directed total space itself. -/
theorem directed_equation (u : maximalIdeal R)
    (x : total (ResidueField R) p (affinePoint s hs base v)) :
    scalarGerm x ((Limits.pullback.fst p (affinePoint s hs base v).val).appTop
        (baseEquation p u)) =
      algebraMap (ResidueField R) _ (cotangentValue u v) *
        scalarGerm x (parameterOn _ (projection _ p (affinePoint s hs base v))) := by
  let a := affinePoint s hs base v
  let f := Limits.pullback.fst p a.val
  let g := projection (ResidueField R) p a
  have h : f ≫ p = g ≫ Spec.map (CommRingCat.ofHom (tangentMap s hs v)) :=
    Limits.pullback.condition
  change scalarGerm x (f.appTop (baseScalar p u.val)) = _
  rw [scalar_square p f g _ h]
  change scalarGerm x (baseScalar g (tangentMap s hs v u)) = _
  rw [tangent_entry,linear_eps,_root_.map_mul]
  exact parameter_scalarGerm (ResidueField R) g rfl (cotangentValue u v) x
end

section
/-! Paper I, Proposition 2.6. Free local coordinates on the ordered slice give every velocity fixing the frame. -/
variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  {ι : Type*} (F : Option (Fin 3) ↪ ι) (u : ι → Fin 2 → maximalIdeal R)

theorem prescribe_dual {k V J : Type*} [Field k] [AddCommGroup V] [Module k V]
    {v : J → V} (h : LinearIndependent k v) (d : J → k) :
    ∃ l : Module.Dual k V, ∀ i, l (v i) = d i := by
  obtain ⟨g,hg⟩ := (Finsupp.linearCombination k v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h)
  refine ⟨(Finsupp.linearCombination k d).comp g,fun i => ?_⟩
  have e := LinearMap.congr_fun hg (Finsupp.single i 1)
  rw [LinearMap.comp_apply,Finsupp.linearCombination_single,one_smul,LinearMap.id_apply] at e
  rw [LinearMap.comp_apply,e,Finsupp.linearCombination_single,one_smul]

/-- In local displacement coordinates the four marked points are fixed
identically and the two parameters of every other point are independent
in the cotangent space. No choice of tangent vectors is part of the data. -/
structure SliceParameters : Prop where
  fixed : ∀ j k, u (F j) k = 0
  free : LinearIndependent (ResidueField R)
    (fun z : {i // i ∉ Set.range F} × Fin 2 =>
      (maximalIdeal R).toCotangent (u z.1.val z.2))

theorem parameters_surjective (P : SliceParameters F u)
    (d : ι → Fin 2 → ResidueField R) (hd : fixes (ResidueField R) F d) :
    ∃ v : Module.Dual (ResidueField R) (CotangentSpace R), ∀ i k,
      cotangentValue (u i k) v = d i k := by
  obtain ⟨v,hv⟩ := prescribe_dual P.free (fun z => d z.1.val z.2)
  refine ⟨v,fun i k => ?_⟩
  by_cases h : i ∈ Set.range F
  · obtain ⟨j,rfl⟩ := h
    change v ((maximalIdeal R).toCotangent (u (F j) k)) = d (F j) k
    rw [P.fixed,map_zero,map_zero,hd j]
    rfl
  exact hv (⟨i,h⟩,k)
end

end
end EPI.Incidence.PlaneMotion
