import EPINativeAffineChartFractionCoordinates

/-! Literal rational-coordinate naturality for commuting dominant
morphisms and chosen affine charts. Polynomial coordinates are not
reselected after extension of scalars or a field automorphism:
the actual chart square and the actual blowdown square determine
their pullback under the same two supplied fraction-field readbacks. -/
namespace EPI.NativeAffineCoordinateNaturality
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry
open EPI.NativeAffineChartFractionCoordinates
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private theorem functionFieldMap_eq_of_eq
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f g : X ⟶ Y) [IsDominant f] [IsDominant g] (h : f = g) :
    f.functionFieldMap = g.functionFieldMap := by
  subst g
  rfl

/-- An actual commuting square gives the same rational pullback along
both paths, with the actual native function fields on all four corners. -/
theorem actual_native_function_field_commuting_square
    {A B C D : Scheme.{u}} [IsIntegral A] [IsIntegral B] [IsIntegral C] [IsIntegral D]
    (f : A ⟶ B) (g : B ⟶ D) (f' : A ⟶ C) (g' : C ⟶ D)
    [IsDominant f] [IsDominant g] [IsDominant f'] [IsDominant g']
    (hs : f ≫ g = f' ≫ g') (r : D.functionField) :
    f.functionFieldMap (g.functionFieldMap r) =
      f'.functionFieldMap (g'.functionFieldMap r) := by
  calc
    _ = (f ≫ g).functionFieldMap r :=
      (ConcreteCategory.congr_hom (Scheme.Hom.functionFieldMap_comp f g) r).symm
    _ = (f' ≫ g').functionFieldMap r :=
      ConcreteCategory.congr_hom (functionFieldMap_eq_of_eq _ _ hs) r
    _ = _ := ConcreteCategory.congr_hom (Scheme.Hom.functionFieldMap_comp f' g') r

section Charts
variable {k L R S : Type u} [Field k] [Field L]
  [CommRing R] [IsDomain R] [Algebra k R]
  [CommRing S] [IsDomain S] [Algebra L S]
  {P P' : Scheme.{u}} [IsIntegral P] [IsIntegral P']
  [P.Over (Spec (CommRingCat.of k))] [P'.Over (Spec (CommRingCat.of L))]
  (j : Spec (CommRingCat.of R) ⟶ P) [IsOpenImmersion j] [IsDominant j]
  (j' : Spec (CommRingCat.of S) ⟶ P') [IsOpenImmersion j'] [IsDominant j']
  (hj : j ≫ (P ↘ Spec (CommRingCat.of k)) = Spec.map (CommRingCat.ofHom (algebraMap k R)))
  (hj' : j' ≫ (P' ↘ Spec (CommRingCat.of L)) = Spec.map (CommRingCat.ofHom (algebraMap L S)))
  (ρ : P' ⟶ P) [IsDominant ρ] (μ : R →+* S) [IsDominant (Spec.map (CommRingCat.ofHom μ))]

/-- The actual induced map is the specified coefficient-ring map on
every polynomial in the same chosen affine chart coordinates. -/
theorem actual_native_affine_fraction_chart_naturality
    (hs : j' ≫ ρ = Spec.map (CommRingCat.ofHom μ) ≫ j) (a : R) :
    ρ.functionFieldMap
      ((j.functionFieldAlgEquivOfIsOpenImmersion hj (FractionRing R)).symm
        (algebraMap R (FractionRing R) a)) =
    (j'.functionFieldAlgEquivOfIsOpenImmersion hj' (FractionRing S)).symm
      (algebraMap S (FractionRing S) (μ a)) := by
  let v := (j.functionFieldAlgEquivOfIsOpenImmersion hj (FractionRing R)).symm
    (algebraMap R (FractionRing R) a)
  let w := (j'.functionFieldAlgEquivOfIsOpenImmersion hj' (FractionRing S)).symm
    (algebraMap S (FractionRing S) (μ a))
  change ρ.functionFieldMap v = w
  apply j'.functionFieldMap.hom.injective
  calc
    _ = (Spec.map (CommRingCat.ofHom μ)).functionFieldMap (j.functionFieldMap v) :=
      actual_native_function_field_commuting_square j' ρ (Spec.map (CommRingCat.ofHom μ)) j hs v
    _ = (Spec.map (CommRingCat.ofHom μ)).functionFieldMap
        (algebraMap R (Spec (CommRingCat.of R)).functionField a) :=
      congrArg ((Spec.map (CommRingCat.ofHom μ)).functionFieldMap)
        (actual_native_affine_chart_fraction_coordinate_pullback j hj a)
    _ = algebraMap S (Spec (CommRingCat.of S)).functionField (μ a) :=
      TauCeti.functionFieldMap_specMap_algebraMap R μ a
    _ = _ := (actual_native_affine_chart_fraction_coordinate_pullback j' hj' (μ a)).symm

/-- Transport the coordinate readback through the same two actual
dominant blowdowns. The readback hypotheses are exactly the native
original function-field equivalences, not an assumed scalar action. -/
theorem actual_native_blowdown_affine_fraction_naturality
    (hs : j' ≫ ρ = Spec.map (CommRingCat.ofHom μ) ≫ j)
    {X X' : Scheme.{u}} [IsIntegral X] [IsIntegral X']
    [X.Over (Spec (CommRingCat.of k))] [X'.Over (Spec (CommRingCat.of L))]
    (β : X ⟶ P) [IsDominant β] (β' : X' ⟶ P') [IsDominant β']
    (f : X' ⟶ X) [IsDominant f] (hβ : f ≫ β = β' ≫ ρ)
    (e : X.functionField ≃ₐ[k] FractionRing R)
    (e' : X'.functionField ≃ₐ[L] FractionRing S)
    (hRead : ∀ r : P.functionField, e (β.functionFieldMap r) =
      (j.functionFieldAlgEquivOfIsOpenImmersion hj (FractionRing R)) r)
    (hRead' : ∀ r : P'.functionField, e' (β'.functionFieldMap r) =
      (j'.functionFieldAlgEquivOfIsOpenImmersion hj' (FractionRing S)) r)
    (a : R) :
    f.functionFieldMap (e.symm (algebraMap R (FractionRing R) a)) =
      e'.symm (algebraMap S (FractionRing S) (μ a)) := by
  let v := (j.functionFieldAlgEquivOfIsOpenImmersion hj (FractionRing R)).symm
    (algebraMap R (FractionRing R) a)
  let w := (j'.functionFieldAlgEquivOfIsOpenImmersion hj' (FractionRing S)).symm
    (algebraMap S (FractionRing S) (μ a))
  have h₁ : e.symm (algebraMap R (FractionRing R) a) = β.functionFieldMap v := by
    apply e.injective
    calc
      _ = algebraMap R (FractionRing R) a := e.apply_symm_apply _
      _ = (j.functionFieldAlgEquivOfIsOpenImmersion hj (FractionRing R)) v :=
        ((j.functionFieldAlgEquivOfIsOpenImmersion hj (FractionRing R)).apply_symm_apply _).symm
      _ = _ := (hRead v).symm
  have h₂ : e'.symm (algebraMap S (FractionRing S) (μ a)) = β'.functionFieldMap w := by
    apply e'.injective
    calc
      _ = algebraMap S (FractionRing S) (μ a) := e'.apply_symm_apply _
      _ = (j'.functionFieldAlgEquivOfIsOpenImmersion hj' (FractionRing S)) w :=
        ((j'.functionFieldAlgEquivOfIsOpenImmersion hj' (FractionRing S)).apply_symm_apply _).symm
      _ = _ := (hRead' w).symm
  calc
    _ = f.functionFieldMap (β.functionFieldMap v) := congrArg f.functionFieldMap h₁
    _ = β'.functionFieldMap (ρ.functionFieldMap v) :=
      actual_native_function_field_commuting_square f β β' ρ hβ v
    _ = β'.functionFieldMap w :=
      congrArg β'.functionFieldMap (actual_native_affine_fraction_chart_naturality j j' hj hj' ρ μ hs a)
    _ = _ := h₂.symm

end Charts
end
end EPI.NativeAffineCoordinateNaturality
