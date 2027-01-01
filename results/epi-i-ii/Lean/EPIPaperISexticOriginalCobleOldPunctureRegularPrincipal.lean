import EPIPaperISexticOriginalCoblePlaneChartRegularCoefficient
import EPIPaperISexticOriginalCobleOldTotalCartierOnPuncture
import EPIPaperISexticOriginalPlaneStandardCover

/-! Exact original strict-transform regular principal equations over the
true old puncture. The proof uses the actual two selected open immersions
and the strict comap equality, not the old twisting-frame subtree. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open EPIPaperI.ActualPlaneChartZero.NativeScheme (originalPlane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

private abbrev AffineImage {X Z : Scheme.{u}} (f : X ⟶ Z) [IsOpenImmersion f]
    (A : X.affineOpens) : Z.affineOpens :=
  ⟨f ''ᵁ A.val, A.property.image_of_isOpenImmersion f⟩

private def RegularPrincipalOn {X : Scheme.{u}} (D : X.IdealSheafData) (A : X.affineOpens) : Prop :=
  ∃ a : Γ(X,A.val), IsRegular a ∧ D.ideal A = Ideal.span (Set.singleton a)

private theorem regular_of_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) {x : R} (h : IsRegular x) : IsRegular (e x) := by
  constructor
  · intro a b hab
    apply e.symm.injective
    exact h.left (by simpa only [map_mul, e.symm_apply_apply] using congrArg e.symm hab)
  · intro a b hab
    apply e.symm.injective
    exact h.right (by simpa only [map_mul, e.symm_apply_apply] using congrArg e.symm hab)

private theorem regularPrincipalOn_affineImage_iff {X Z : Scheme.{u}}
    (f : X ⟶ Z) [IsOpenImmersion f] (A : X.affineOpens) (D : Z.IdealSheafData) :
    RegularPrincipalOn D (AffineImage f A) ↔ RegularPrincipalOn (D.comap f) A := by
  let V := AffineImage f A
  let e : Γ(Z,V.val) ≃+* Γ(X,A.val) :=
    (f.appIso A.val).commRingCatIsoToRingEquiv
  let b := e.symm.toRingHom
  have hc : (D.comap f).ideal A = (D.ideal V).comap b :=
    ideal_comap_of_isOpenImmersion D f A
  have hm : ((D.comap f).ideal A).map b = D.ideal V :=
    (congrArg (Ideal.map b) hc).trans (Ideal.map_comap_of_surjective b e.symm.surjective _)
  have hs (a : Γ(X,A.val)) : (Ideal.span (Set.singleton a)).map b =
      Ideal.span (Set.singleton (e.symm a)) := by
    rw [Ideal.map_span]
    exact congrArg _ (Set.image_singleton (f := b) (a := a))
  constructor
  · rintro ⟨a,ha,hD⟩
    refine ⟨e a, regular_of_ringEquiv e ha, ?_⟩
    have hi : Function.Injective (Ideal.map b) :=
      e.symm.idealComapOrderIso.symm.injective
    apply hi
    calc
      _ = D.ideal V := hm
      _ = Ideal.span (Set.singleton a) := hD
      _ = _ := ((hs (e a)).trans (congrArg (fun x => Ideal.span (Set.singleton x))
        (e.symm_apply_apply a))).symm
  · rintro ⟨a,ha,hD⟩
    exact ⟨e.symm a, regular_of_ringEquiv e.symm ha,
      hm.symm.trans ((congrArg (Ideal.map b) hD).trans (hs a))⟩

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev Y := OriginalCobleGluedOldArm K
private abbrev P := (originalCobleOldPuncturedOpen K).toScheme
private abbrev j : P K ⟶ Y K := originalCobleOldPuncturedLeg K
private abbrev π := originalCobleGluedOldProjection K
private abbrev g : P K ⟶ originalPlane K := j K ≫ π K
private abbrev I := (literalSexticOriginalQuotientToPlane K).ker
private abbrev D := originalCobleStrictTransformIdeal K

private theorem g_open : IsOpenImmersion (g K) := by
  let U := originalCobleMarkedPlaneComplement K
  let f := morphismRestrict (π K) U
  let _ : IsIso f := originalCobleGluedOldProjection_restrict_isIso K
  have h : IsOpenImmersion (f ≫ U.ι) := IsOpenImmersion.comp f U.ι
  exact (congrArg (fun a : P K ⟶ originalPlane K => IsOpenImmersion a)
    (morphismRestrict_ι (π K) U)).mp h

/-- A point of the true old puncture lies in an affine open of the actual
same old surface on which the actual strict-transform ideal has a regular generator. -/
theorem originalCobleOldStrictTransform_regular_principal_at_puncture
    (x : Y K) (hx : x ∈ originalCobleOldPuncturedOpen K) :
    ∃ A : (Y K).affineOpens, x ∈ A.val ∧
      ∃ a : Γ(Y K,A.val), IsRegular a ∧ (D K).ideal A = Ideal.span (Set.singleton a) := by
  let _ : IsOpenImmersion (g K) := g_open K
  let _ : IsOpenImmersion (j K) := inferInstanceAs
    (IsOpenImmersion (originalCobleOldPuncturedOpen K).ι)
  let y : P K := ⟨x,hx⟩
  have hz : g K y ∈ ⨆ i : Fin 3, Proj.basicOpen (planeGrade K) (planeY K i) :=
    (literalSexticOriginalPlane_standardCover K).ge (Opens.mem_top (g K y))
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hz
  let k := originalCoblePlaneChartSpecInclusion K i
  let _ : IsOpenImmersion k := inferInstanceAs
    (IsOpenImmersion (Proj.awayι (planeGrade K) (planeY K i) (planeY_grade K i) Nat.zero_lt_one))
  have hki : g K y ∈ k.opensRange :=
    (congrArg (fun U => g K y ∈ U)
      (Proj.opensRange_awayι (planeGrade K) (planeY K i) (planeY_grade K i) Nat.zero_lt_one)).mpr hi
  have hy : y ∈ (g K) ⁻¹ᵁ k.opensRange := (Scheme.Hom.mem_preimage (g K)).mpr hki
  obtain ⟨B,hB,hyB,hSub⟩ := exists_isAffineOpen_mem_and_subset hy
  let A : (P K).affineOpens := ⟨B,hB⟩
  let V := AffineImage (g K) A
  have hV : V.val ≤ k.opensRange :=
    ((g K).image_mono (show A.val ≤ (g K) ⁻¹ᵁ k.opensRange from hSub)).trans
      ((g K).image_preimage_le k.opensRange)
  let C : (OriginalCoblePlaneChartSpec K i).affineOpens :=
    ⟨k ⁻¹ᵁ V.val, V.property.preimage_of_isOpenImmersion k hV⟩
  have hzV : g K y ∈ V.val := ⟨y,hyB,rfl⟩
  obtain ⟨w,hw⟩ := Scheme.Hom.mem_opensRange.mp (hV hzV)
  have hwC : w ∈ C.val :=
    (Scheme.Hom.mem_preimage k).mpr ((congrArg (fun z => z ∈ V.val) hw).mpr hzV)
  let _ : Nonempty C.val := ⟨⟨w,hwC⟩⟩
  have hC : RegularPrincipalOn ((I K).comap k) C := by
    obtain ⟨hr,hs⟩ := originalCoblePlaneChartSextic_regular_principal_on_affine K i C
    exact ⟨_,hr,hs⟩
  have hImage : AffineImage k C = V := by
    apply Subtype.ext
    exact (k.image_preimage_eq_opensRange_inf V.val).trans (inf_eq_right.mpr hV)
  have hPlane₀ : RegularPrincipalOn (I K) (AffineImage k C) :=
    (regularPrincipalOn_affineImage_iff k C (I K)).mpr hC
  have hPlane : RegularPrincipalOn (I K) V :=
    (congrArg (RegularPrincipalOn (I K)) hImage).mp hPlane₀
  have hP : RegularPrincipalOn ((I K).comap (g K)) A :=
    (regularPrincipalOn_affineImage_iff (g K) A (I K)).mp hPlane
  have hD : (D K).comap (j K) = (I K).comap (g K) :=
    (originalCobleStrictTransformIdeal_restrict_eq_pulled K).trans
      (comap_comp (I K) (j K) (π K)).symm
  have hPull : RegularPrincipalOn ((D K).comap (j K)) A :=
    (congrArg (fun T : (P K).IdealSheafData => RegularPrincipalOn T A) hD).mpr hP
  exact ⟨AffineImage (j K) A, ⟨y,hyB,rfl⟩,
    (regularPrincipalOn_affineImage_iff (j K) A (D K)).mpr hPull⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
