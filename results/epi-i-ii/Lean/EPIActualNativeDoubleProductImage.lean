import EPIActualNativeRegularProductPullback

/-! Two genuine native ideal-times inclusions and another actual map
are identified by equality of their affine principal images. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.IdealSheafData
open EPI.ActualNativeRegularProductPullback EPI.ActualNativeRestrictedImage
open EPI.ActualRegularPrincipalPullback
open scoped AlgebraicGeometry

namespace EPI.ActualNativeDoubleProductImage
universe u
variable {X : Scheme.{u}}
private abbrev O (T : Scheme.{u}) : T.Modules := SheafOfModules.unit T.ringCatSheaf

abbrev doubleProductι (I J : X.IdealSheafData) (M : X.Modules) :
    product J (product I M) ⟶ M :=
  productι J (product I M) ≫ productι I M

theorem actual_double_product_has_native_coefficient
    (I J : X.IdealSheafData) (M : X.Modules) (U : X.affineOpens) (a b : Γ(X,U.val))
    (ha : IsRegular a) (hb : IsRegular b)
    (hI : I.ideal U = Ideal.span (Set.singleton a))
    (hJ : J.ideal U = Ideal.span (Set.singleton b))
    (e : O U.val.toScheme ≅ M.restrict U.val.ι) :
    ∃ eIJ : O U.val.toScheme ≅ (product J (product I M)).restrict U.val.ι,
      eIJ.hom ≫ (restrictFunctor U.val.ι).map (doubleProductι I J M) =
        (O U.val.toScheme).globalSectionsSmul (U.val.topIso.inv (a * b)) ≫ e.hom := by
  obtain ⟨eI,hA⟩ := actual_regular_product_has_native_coefficient I M U a ha hI e
  obtain ⟨eIJ,hB⟩ := actual_regular_product_has_native_coefficient J (product I M) U b hb hJ eI
  refine ⟨eIJ,?_⟩
  let L := restrictFunctor U.val.ι
  let S := O U.val.toScheme
  change eIJ.hom ≫ L.map (productι J (product I M) ≫ productι I M) =
    S.globalSectionsSmul (U.val.topIso.inv (a*b)) ≫ e.hom
  have hq : U.val.topIso.inv (a*b) = U.val.topIso.inv a * U.val.topIso.inv b :=
    map_mul U.val.topIso.inv.hom a b
  rw [Functor.map_comp, ← Category.assoc, hB, Category.assoc, hA, ← Category.assoc,
    ← globalSectionsSmul_mul, hq]

private theorem map_native_span {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (a : R) :
    (Ideal.span (Set.singleton a)).map f = Ideal.span (Set.singleton (f a)) :=
  (Ideal.map_span f _).trans (congrArg Ideal.span (Set.image_singleton (f := f) (a := a)))

private theorem regular_native_coefficients
    (I J : X.IdealSheafData) (U : X.affineOpens) (a b c : Γ(X,U.val))
    (ha : IsRegular a) (hb : IsRegular b)
    (hI : I.ideal U = Ideal.span (Set.singleton a))
    (hJ : J.ideal U = Ideal.span (Set.singleton b))
    (hC : (I*J).ideal U = Ideal.span (Set.singleton c)) :
    IsRegular (U.val.topIso.inv (a*b)) ∧ IsRegular (U.val.topIso.inv c) ∧
      Ideal.span (Set.singleton (U.val.topIso.inv (a*b))) =
        Ideal.span (Set.singleton (U.val.topIso.inv c)) := by
  let r := U.val.topIso.inv.hom
  have hSpan : Ideal.span (Set.singleton (a*b)) = Ideal.span (Set.singleton c) := by
    change I.ideal U * J.ideal U = Ideal.span (Set.singleton c) at hC
    exact (Ideal.span_singleton_mul_span_singleton a b).symm.trans
      ((congrArg₂ (fun P Q : Ideal Γ(X,U.val) => P * Q) hI.symm hJ.symm).trans hC)
  have hAb : a*b ∈ Ideal.span (Set.singleton c) :=
    (congrArg (fun Q : Ideal Γ(X,U.val) => a*b ∈ Q) hSpan).mp
      (Ideal.subset_span (Set.mem_singleton (a*b)))
  exact ⟨EPI.NativeSectionNaturality.regular_top U.val (ha.mul hb),
    EPI.NativeSectionNaturality.regular_top U.val (regular_of_regular_mem_principal (ha.mul hb) hAb),
    (map_native_span r (a*b)).symm.trans
      ((congrArg (Ideal.map r) hSpan).trans (map_native_span r c))⟩

abbrev HasCofinalCommonDoubleProductImage (I J : X.IdealSheafData)
    {M N : X.Modules} (f : N ⟶ M) : Prop :=
  ∀ (T : X.Opens) (x : T), ∃ (U : X.affineOpens) (_ : U.val ≤ T),
    x.val ∈ U.val ∧ ∃ (a b c : Γ(X,U.val))
      (e : O U.val.toScheme ≅ M.restrict U.val.ι)
      (eN : O U.val.toScheme ≅ N.restrict U.val.ι),
      IsRegular a ∧ IsRegular b ∧ I.ideal U = Ideal.span (Set.singleton a) ∧
        J.ideal U = Ideal.span (Set.singleton b) ∧
        (I*J).ideal U = Ideal.span (Set.singleton c) ∧
        eN.hom ≫ (restrictFunctor U.val.ι).map f =
          (O U.val.toScheme).globalSectionsSmul (U.val.topIso.inv c) ≫ e.hom

/-- The resulting native isomorphism commutes with the original
insertion, not merely with the isomorphism type of the ambient module. -/
theorem native_double_product_iso_of_cofinal_common_image (I J : X.IdealSheafData)
    {M N : X.Modules} (f : N ⟶ M) (h : HasCofinalCommonDoubleProductImage I J f) :
    ∃ e : product J (product I M) ≅ N, e.hom ≫ f = doubleProductι I J M := by
  refine native_iso_of_cofinal_framed_principal_images (doubleProductι I J M) f ?_
  intro T x
  obtain ⟨U,hUT,hx,a,b,c,e,eN,ha,hb,hI,hJ,hC,hF⟩ := h T x
  obtain ⟨eIJ,heIJ⟩ := actual_double_product_has_native_coefficient I J M U a b ha hb hI hJ e
  obtain ⟨hr,hc,he⟩ := regular_native_coefficients I J U a b c ha hb hI hJ hC
  exact ⟨U.val,homOfLE hUT,hx,eIJ,eN,e,_,_,hr,hc,heIJ,hF,he⟩

end EPI.ActualNativeDoubleProductImage
