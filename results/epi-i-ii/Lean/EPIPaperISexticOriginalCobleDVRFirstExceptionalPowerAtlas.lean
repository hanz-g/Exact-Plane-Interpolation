import EPIPaperISexticOriginalCobleDVRFirstExceptionalIdealSpecialization
import EPIPaperICobleSecondNativeExceptionalPowerActualOpenSections
import EPIPaperICobleSecondNativeAllDegreeOneCover

/-! Genuine regular principal frames of the original first-family
marked exceptional ideal, on the two actual first Rees arms. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace BiranII
open AlgebraicGeometry.Scheme.IdealSheafData EPIPaperI.CobleSecondBlowupChart
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center)
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev J := originalCobleDVRFirstMarkedExceptionalIdeal K v
private abbrev I := center (originalCobleDVRMarkedArc K v)
private abbrev P := originalCobleDVRProjectiveCenter K v
private abbrev F := originalCobleDVRFirstGlued K v

theorem originalCobleDVRFirstMarkedExceptionalIdeal_left :
    (J K v).comap (originalCobleDVRFirstLeft K v) = nativeExceptionalIdealSheaf (I K v) := by
  let a := originalCobleDVRFirstLeft K v
  let p := originalCobleDVRFirstProjection K v
  let b := originalCobleDVRPlaneParameterization K
  let g := reesProjToBaseSpec (I K v)
  have h : a ≫ p = g ≫ b := (originalCobleDVRFirstLeft_cartesian K v).w.symm
  calc
    _ = (P K v).comap (a ≫ p) := (comap_comp _ a p).symm
    _ = (P K v).comap (g ≫ b) := congrArg (fun f => (P K v).comap f) h
    _ = ((P K v).comap b).comap g := comap_comp _ g b
    _ = _ := (congrArg (fun H => H.comap g) (originalCobleDVRProjectiveCenter_X₀_sheaf K v)).trans
      (nativeExceptionalIdealSheaf_eq_comap (I K v)).symm

theorem originalCobleDVRFirstMarkedExceptionalIdeal_right :
    (J K v).comap (originalCobleDVRFirstRight K v) = ⊤ := by
  let a := originalCobleDVRFirstRight K v
  let p := originalCobleDVRFirstProjection K v
  let b := (originalCobleDVROffCenter K v).ι
  have h : a ≫ p = b := ((originalCobleDVRFirstRight_cartesian K v).w.symm).trans (Category.id_comp b)
  exact (comap_comp (P K v) a p).symm.trans
    ((congrArg (fun f => (P K v).comap f) h).trans
      (originalCobleDVRProjectiveCenter_complement_unit K v))

private theorem image_open_regularPrincipal {Y X : Scheme.{u}} (a : Y ⟶ X)
    [IsOpenImmersion a] (L : X.IdealSheafData) (V : Y.affineOpens)
    (c : Γ(Y,V.val)) (hc : IsRegular c)
    (h : (L.comap a).ideal V = Ideal.span (Set.singleton c)) :
    let W : X.affineOpens := ⟨a ''ᵁ V.val, V.property.image_of_isOpenImmersion a⟩
    ∃ d : Γ(X,W.val), IsRegular d ∧ L.ideal W = Ideal.span (Set.singleton d) := by
  let W : X.affineOpens := ⟨a ''ᵁ V.val,V.property.image_of_isOpenImmersion a⟩
  let E : Γ(X,W.val) ≅ Γ(Y,V.val) := a.appIso V.val
  let d : Γ(X,W.val) := E.inv c
  have hr : IsRegular d := by
    apply (Commute.isRegular_iff (fun r => mul_comm d r)).mpr
    intro x y hxy
    apply (ConcreteCategory.bijective_of_isIso E.hom).1
    apply hc.left
    have hd : E.hom d = c := E.inv_hom_id_apply c
    have hm := congrArg (fun z : Γ(X,W.val) => E.hom z) hxy
    rw [map_mul,map_mul,hd] at hm
    exact hm
  have he : (L.ideal W).comap E.inv.hom = Ideal.span (Set.singleton c) :=
    (ideal_comap_of_isOpenImmersion L a V).symm.trans h
  refine ⟨d,hr,?_⟩
  have hs : Function.Surjective E.inv.hom := (ConcreteCategory.bijective_of_isIso E.inv).2
  calc
    L.ideal W = ((L.ideal W).comap E.inv.hom).map E.inv.hom :=
      (Ideal.map_comap_of_surjective E.inv.hom hs _).symm
    _ = (Ideal.span (Set.singleton c)).map E.inv.hom :=
      congrArg (Ideal.map E.inv.hom) he
    _ = Ideal.span (Set.singleton d) :=
      (Ideal.map_span E.inv.hom _).trans (congrArg Ideal.span Set.image_singleton)

theorem originalCobleDVRFirstMarkedExceptionalPower_regularPrincipal_everywhere
    (q : ℕ) (x : F K v) :
    ∃ V : (F K v).affineOpens, x ∈ V.val ∧
      ∃ c : Γ(F K v,V.val), IsRegular c ∧
        ((J K v)^q).ideal V = Ideal.span (Set.singleton c) := by
  let C := originalCobleDVRFirstTwoArmCover K v
  obtain ⟨k,y,hy⟩ := C.exists_eq x
  change Bool at k
  cases k
  · let a := originalCobleDVRFirstLeft K v
    let _ : IsOpenImmersion a :=
      MorphismProperty.of_isPullback (originalCobleDVRFirstLeft_cartesian K v)
        (originalCobleDVRPlaneParameterization_isOpenImmersion K)
    let W := nativeReesDegreeOneOpenCover (I K v)
    obtain ⟨t,z,hz⟩ := W.exists_eq y
    let T := nativeExceptionalPowerActualChartOpen (I K v) t
    let f := ambientNativeChartArrow (I K v) t
    have hT : T = f.opensRange := f.image_top_eq_opensRange
    have ha : IsAffineOpen T := by
      rw [hT]
      exact isAffineOpen_opensRange f
    let V : (originalCobleDVRNativeLeftArm K v).affineOpens := ⟨T,ha⟩
    let L := (J K v)^q
    have hL : L.comap a = nativeExceptionalIdealSheaf (I K v)^q :=
      (comap_pow (J K v) a q).trans (congrArg (fun H => H^q) (originalCobleDVRFirstMarkedExceptionalIdeal_left K v))
    obtain ⟨hr,hp⟩ := nativeExceptionalPower_actualOpen_regularPrincipal (I K v) t q
    have hs : (L.comap a).ideal V = (nativeExceptionalIdealSheaf (I K v)^q).sections T :=
      (congrArg (fun D => D.ideal V) hL).trans
        (sections_eq_ideal (nativeExceptionalIdealSheaf (I K v)^q) V).symm
    have hy' : a y = x := hy
    have hz' : f z = y := hz
    refine ⟨⟨a ''ᵁ V.val,V.property.image_of_isOpenImmersion a⟩,⟨y,⟨z,Set.mem_univ _,hz'⟩,hy'⟩,?_⟩
    exact image_open_regularPrincipal a L V _ hr (hs.trans hp)
  · let a := originalCobleDVRFirstRight K v
    let _ : IsOpenImmersion a :=
      MorphismProperty.of_isPullback (originalCobleDVRFirstRight_cartesian K v)
        (inferInstance : IsOpenImmersion (originalCobleDVROffCenter K v).ι)
    obtain ⟨T,hT,hyT,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
    let V : (originalCobleDVROffCenter K v).toScheme.affineOpens := ⟨T,hT⟩
    let L := (J K v)^q
    have hL : L.comap a = ⊤ :=
      (comap_pow (J K v) a q).trans (by
        rw [originalCobleDVRFirstMarkedExceptionalIdeal_right K v]
        exact (show (1 : (originalCobleDVROffCenter K v).toScheme.IdealSheafData)^q = 1 from one_pow q))
    have hp : (L.comap a).ideal V = Ideal.span (Set.singleton (1 : Γ((originalCobleDVROffCenter K v).toScheme,V.val))) := by
      rw [hL,ideal_top]
      exact (Ideal.span_singleton_one :
        Ideal.span ({(1 : Γ((originalCobleDVROffCenter K v).toScheme,V.val))} :
          Set Γ((originalCobleDVROffCenter K v).toScheme,V.val)) = ⊤).symm
    have hy' : a y = x := hy
    refine ⟨⟨a ''ᵁ V.val,V.property.image_of_isOpenImmersion a⟩,⟨y,hyT,hy'⟩,?_⟩
    exact image_open_regularPrincipal a L V 1 isRegular_one hp

end EPIPaperISexticProj.E0AlgebraicSpecialization
