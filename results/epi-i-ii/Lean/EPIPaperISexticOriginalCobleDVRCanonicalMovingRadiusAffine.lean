import EPIPaperISexticOriginalCobleDVRCanonicalMonomialRadius

/-! The actual canonical radius in Γ(first family,U) is read from the
actual native monomial chart, and its restrictions generate the same
first exceptional ideal on every smaller genuine affine open. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open EPIPaperI.CobleSecondBlowupChart EPIOneMarkedRees
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalCobleDVRSelectedFirstLeft_openImmersion
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev L := originalCobleDVRFirstMarkedExceptionalIdeal K v
private abbrev T (t : actualReesIndex (J K v)) := Spec (CommRingCat.of (actualReesChart (J K v) t))
private abbrev j (t : actualReesIndex (J K v)) := originalCobleDVRCanonicalMonomialChart K v t

theorem originalCobleDVRCanonicalMonomialChart_openImmersion (t : actualReesIndex (J K v)) :
    IsOpenImmersion (j K v t) :=
  IsOpenImmersion.comp (ambientNativeChartArrow (J K v) t) (originalCobleDVRFirstLeft K v)

attribute [local instance] originalCobleDVRCanonicalMonomialChart_openImmersion

def originalCobleDVRCanonicalMovingRadiusAffine (t : actualReesIndex (J K v)) : (Y K v).affineOpens :=
  ⟨j K v t ''ᵁ (⊤ : (T K v t).Opens),(isAffineOpen_top _).image_of_isOpenImmersion _⟩

private abbrev U (t : actualReesIndex (J K v)) := originalCobleDVRCanonicalMovingRadiusAffine K v t
private abbrev e (t : actualReesIndex (J K v)) := (j K v t).appIso (⊤ : (T K v t).Opens)

def originalCobleDVRCanonicalMovingRadiusSection (t : actualReesIndex (J K v)) :
    Γ(Y K v,(U K v t).val) :=
  (e K v t).inv (originalCobleDVRCanonicalMonomialRadius K v t)

theorem originalCobleDVRCanonicalMovingRadiusAffine_selected_eq (t : actualReesIndex (J K v)) :
    (U K v t).val = (originalCobleDVRSelectedGluedAffineOpen K v t 1).val :=
  ((j K v t).image_top_eq_opensRange).trans (originalCobleDVRCanonicalMonomialChart_opensRange K v t)

theorem originalCobleDVRCanonicalMovingRadius_generates (t : actualReesIndex (J K v)) :
    (L K v).ideal (U K v t) = Ideal.span (Set.singleton (originalCobleDVRCanonicalMovingRadiusSection K v t)) := by
  let T₀ := T K v t
  let X : T₀.affineOpens := ⟨⊤,isAffineOpen_top T₀⟩
  let k := (e K v t).inv.hom
  let u := originalCobleDVRCanonicalMonomialRadius K v t
  have hA : ((L K v).comap (j K v t)).ideal X = Ideal.span (Set.singleton u) :=
    (congrArg (fun J : T₀.IdealSheafData => J.ideal X)
      (originalCobleDVRCanonicalMonomialChart_first_exceptional K v t)).trans
      (by
        simp only [ofIdealTop_ideal,homOfLE_refl,op_id]
        change Ideal.map (T₀.presheaf.map (𝟙 (op (⊤ : T₀.Opens)))).hom
          (Ideal.span (Set.singleton u)) = Ideal.span (Set.singleton u)
        let Z : CommRingCat := Γ(T₀,⊤)
        let I : Ideal Z := Ideal.span (Set.singleton u)
        have hr : T₀.presheaf.map (𝟙 (op (⊤ : T₀.Opens))) = (𝟙 Z : Z ⟶ Z) :=
          T₀.presheaf.map_id _
        have hh : (T₀.presheaf.map (𝟙 (op (⊤ : T₀.Opens)))).hom = RingHom.id Z :=
          (congrArg (fun f : Z ⟶ Z => f.hom) hr).trans (CommRingCat.hom_id (R := Z))
        exact (congrArg (fun f : Z →+* Z => Ideal.map f I) hh).trans (Ideal.map_id I))
  have hB : ((L K v).ideal (U K v t)).comap k = Ideal.span (Set.singleton u) :=
    (ideal_comap_of_isOpenImmersion (L K v) (j K v t) X).symm.trans hA
  have hk : Function.Surjective k := (ConcreteCategory.bijective_of_isIso (e K v t).inv).surjective
  exact (Ideal.map_comap_of_surjective k hk _).symm.trans
    ((congrArg (Ideal.map k) hB).trans
      ((Ideal.map_span k (Set.singleton u)).trans
        (congrArg Ideal.span (Set.image_singleton : k '' Set.singleton u = Set.singleton (k u)))))

theorem originalCobleDVRCanonicalMovingRadius_generates_restrict (t : actualReesIndex (J K v))
    (W : (Y K v).affineOpens) (hW : W.val ≤ (U K v t).val) :
    (L K v).ideal W = Ideal.span (Set.singleton
      ((Y K v).presheaf.map (homOfLE hW).op (originalCobleDVRCanonicalMovingRadiusSection K v t))) := by
  let r := ((Y K v).presheaf.map (homOfLE hW).op).hom
  let u := originalCobleDVRCanonicalMovingRadiusSection K v t
  have h := ((L K v).map_ideal hW).symm
  exact h.trans ((congrArg (Ideal.map r) (originalCobleDVRCanonicalMovingRadius_generates K v t)).trans
    ((Ideal.map_span r (Set.singleton u)).trans
       (congrArg Ideal.span (Set.image_singleton : r '' Set.singleton u = Set.singleton (r u)))))

end EPIPaperISexticProj.E0AlgebraicSpecialization
