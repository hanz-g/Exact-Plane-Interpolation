import EPIPaperISexticOriginalAbsoluteStandardOpens

/-! The genuine commutative triangle of sections of the original Q-chart,
its actual F-preimage, and the original target function field. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] (i : Fin 3)

abbrev literalOriginalAbsStdA := Γ(LiteralSexticQuotientProj K, literalOriginalAbsStdOpen K i)
abbrev literalOriginalAbsStdB := Γ(Proj (grade K), literalOriginalAbsStdSourceOpen K i)
abbrev literalOriginalAbsField := (LiteralSexticQuotientProj K).functionField

abbrev literalOriginalAbsStdMap :
    literalOriginalAbsStdA K i ⟶ literalOriginalAbsStdB K i :=
  (literalSexticOriginalToQuotient K).app (literalOriginalAbsStdOpen K i)

def literalOriginalAbsStdBToField [CharZero K] :
    literalOriginalAbsStdB K i ⟶ literalOriginalAbsField K :=
  (Proj (grade K)).germToFunctionField (literalOriginalAbsStdSourceOpen K i) ≫
    inv (literalOriginalGenericFieldArrow K)

private theorem literalOriginalGerm_eqToHom {Y : Scheme.{u}} (U : Y.Opens) {x y : Y}
    (h : x = y) (hx : x ∈ U) (hy : y ∈ U) :
    Y.presheaf.germ U x hx ≫ eqToHom (congrArg (fun p : Y => Y.presheaf.stalk p) h) =
      Y.presheaf.germ U y hy := by
  subst y
  exact Category.comp_id _

theorem literalOriginalAbsStdGermSquare :
    (LiteralSexticQuotientProj K).germToFunctionField (literalOriginalAbsStdOpen K i) ≫
      literalOriginalGenericFieldArrow K =
    literalOriginalAbsStdMap K i ≫
      (Proj (grade K)).germToFunctionField (literalOriginalAbsStdSourceOpen K i) := by
  let P := Proj (grade K)
  let Q := LiteralSexticQuotientProj K
  let U := literalOriginalAbsStdOpen K i
  let F := literalSexticOriginalToQuotient K
  let η := genericPoint P
  let θ := genericPoint Q
  let h : θ = F η := (literalSexticOriginalToQuotient_mapsGeneric K).symm
  let t : Q.presheaf.stalk θ ⟶ Q.presheaf.stalk (F η) :=
    eqToHom (congrArg (fun x : Q => Q.presheaf.stalk x) h)
  let s := F.stalkMap η
  have hθ : θ ∈ U := literalOriginalAbsStdOpen_hasGeneric K i
  have hη : F η ∈ U := h ▸ hθ
  let a := Q.germToFunctionField U
  have ht : a ≫ t = Q.presheaf.germ U (F η) hη :=
    literalOriginalGerm_eqToHom U h hθ hη
  change a ≫ (t ≫ s) = F.app U ≫ P.germToFunctionField (F ⁻¹ᵁ U)
  exact (Category.assoc a t s).symm.trans
    ((congrArg (fun z => z ≫ s) ht).trans (Scheme.Hom.germ_stalkMap F U η hη))

theorem literalOriginalAbsStdMap_comp_toField [CharZero K] :
    literalOriginalAbsStdMap K i ≫ literalOriginalAbsStdBToField K i =
      (LiteralSexticQuotientProj K).germToFunctionField (literalOriginalAbsStdOpen K i) := by
  let k := literalOriginalGenericFieldArrow K
  let _ : IsIso k := literalOriginalGenericFieldArrow_isIso K
  let a := literalOriginalAbsStdMap K i
  let jQ := (LiteralSexticQuotientProj K).germToFunctionField (literalOriginalAbsStdOpen K i)
  let jP := (Proj (grade K)).germToFunctionField (literalOriginalAbsStdSourceOpen K i)
  have h : jQ ≫ k = a ≫ jP := literalOriginalAbsStdGermSquare K i
  have hi : (a ≫ (jP ≫ inv k)) ≫ k = a ≫ jP := by
    simp [Category.assoc]
  change a ≫ (jP ≫ inv k) = jQ
  exact (cancel_mono k).mp (hi.trans h.symm)

theorem literalOriginalAbsStdScalarTower [CharZero K] :
    let _ : Algebra (literalOriginalAbsStdA K i) (literalOriginalAbsStdB K i) :=
      (literalOriginalAbsStdMap K i).hom.toAlgebra
    let _ : Algebra (literalOriginalAbsStdA K i) (literalOriginalAbsField K) :=
      ((LiteralSexticQuotientProj K).germToFunctionField (literalOriginalAbsStdOpen K i)).hom.toAlgebra
    let _ : Algebra (literalOriginalAbsStdB K i) (literalOriginalAbsField K) :=
      (literalOriginalAbsStdBToField K i).hom.toAlgebra
    IsScalarTower (literalOriginalAbsStdA K i) (literalOriginalAbsStdB K i)
      (literalOriginalAbsField K) := by
  let A := literalOriginalAbsStdA K i
  let B := literalOriginalAbsStdB K i
  let L := literalOriginalAbsField K
  let jQ := (LiteralSexticQuotientProj K).germToFunctionField (literalOriginalAbsStdOpen K i)
  let f := literalOriginalAbsStdMap K i
  let j := literalOriginalAbsStdBToField K i
  let _ : Algebra A B := f.hom.toAlgebra
  let _ : Algebra A L := jQ.hom.toAlgebra
  let _ : Algebra B L := j.hom.toAlgebra
  change IsScalarTower A B L
  exact IsScalarTower.of_algebraMap_eq'
    (congrArg (fun a : A ⟶ L => a.hom) (literalOriginalAbsStdMap_comp_toField K i).symm)

theorem literalOriginalAbsStdB_fractionRing [CharZero K] :
    let _ : Algebra (literalOriginalAbsStdB K i) (literalOriginalAbsField K) :=
      (literalOriginalAbsStdBToField K i).hom.toAlgebra
    IsFractionRing (literalOriginalAbsStdB K i) (literalOriginalAbsField K) := by
  let P := Proj (grade K)
  let V := literalOriginalAbsStdSourceOpen K i
  let B := literalOriginalAbsStdB K i
  let L := literalOriginalAbsField K
  let k := literalOriginalGenericFieldArrow K
  let _ : IsIso k := literalOriginalGenericFieldArrow_isIso K
  let _ : Algebra B L := (literalOriginalAbsStdBToField K i).hom.toAlgebra
  let _ : IsFractionRing B P.functionField :=
    functionField_isFractionRing_of_isAffineOpen P V (literalOriginalAbsStdSourceOpen_isAffine K i)
  let e₀ : P.functionField ≃+* L := (asIso k).symm.commRingCatIsoToRingEquiv
  let e : P.functionField ≃ₐ[B] L :=
    AlgEquiv.ofCommutes e₀ fun b => rfl
  change IsFractionRing B L
  exact IsFractionRing.of_algEquiv e

end EPIPaperISexticProj
