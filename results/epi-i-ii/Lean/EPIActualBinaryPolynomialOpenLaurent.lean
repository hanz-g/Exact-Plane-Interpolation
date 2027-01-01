import EPIPaperICobleStandardBinaryProjLaurent

/-! A binary affine-line overlap is not identified by point sets alone.
The left open is the exact basic open; one same-base scalar map and
the reciprocal identity determine the right scheme arrow. -/
noncomputable section
namespace EPI.ActualBinaryPolynomialOpenLaurent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits EPIPaperI.CobleSecondBlowupChart
open scoped Polynomial AlgebraicGeometry
set_option autoImplicit false
universe u
variable (D : Type u) [CommRing D]

abbrev P := CommRingCat.of (Polynomial D)
abbrev T := CommRingCat.of (standardBinaryLaurentRing D)
abbrev base : Spec (P D) ⟶ Spec (CommRingCat.of D) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : D →+* Polynomial D))
abbrev L : Spec (T D) ⟶ Spec (P D) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial D) (standardBinaryLaurentRing D)))
abbrev R : Spec (T D) ⟶ Spec (P D) :=
  Spec.map (CommRingCat.ofHom (standardBinaryLaurentReverse D))

theorem affine_polynomial_right_arrow_of_coeff_and_reciprocal
    (f : Spec (T D) ⟶ Spec (P D)) (hBase : f ≫ base D = L D ≫ base D)
    (hX : algebraMap (Polynomial D) (standardBinaryLaurentRing D) Polynomial.X *
      (Spec.preimage f).hom Polynomial.X = 1) : f = R D := by
  let b : Polynomial D →+* standardBinaryLaurentRing D := (Spec.preimage f).hom
  let a : Polynomial D →+* standardBinaryLaurentRing D := algebraMap _ _
  let c : D →+* standardBinaryLaurentRing D := a.comp Polynomial.C
  let x : Polynomial D := Polynomial.X
  let w : standardBinaryLaurentRing D := IsLocalization.Away.invSelf x
  have hC₀ : b.comp Polynomial.C = a.comp Polynomial.C := by
    have hb := congrArg (fun q : Spec (T D) ⟶ Spec (CommRingCat.of D) =>
      Spec.preimage q) hBase
    rw [Spec.preimage_comp, Spec.preimage_comp] at hb
    let C : CommRingCat.of D ⟶ P D := CommRingCat.ofHom Polynomial.C
    let A : P D ⟶ T D := CommRingCat.ofHom a
    have hc : C ≫ Spec.preimage f = C ≫ A := by
      simpa only [base,L,Spec.preimage_map] using hb
    calc
      b.comp Polynomial.C = (C ≫ Spec.preimage f).hom :=
        (CommRingCat.hom_comp C (Spec.preimage f)).symm
      _ = (C ≫ A).hom := congrArg (fun p : CommRingCat.of D ⟶ T D => p.hom) hc
      _ = a.comp Polynomial.C := CommRingCat.hom_comp C A
  have hW : a x * w = 1 := IsLocalization.Away.mul_invSelf x
  have hBx : b x = w := by
    calc
      b x = (w * a x) * b x := by rw [mul_comm w (a x),hW,one_mul]
      _ = w * (a x * b x) := mul_assoc _ _ _
      _ = w * 1 := congrArg (fun z => w*z) hX
      _ = w := mul_one _
  have h : b = standardBinaryLaurentReverse D := by
    apply Polynomial.ringHom_ext
    · intro v
      exact (RingHom.congr_fun hC₀ v).trans (Polynomial.eval₂_C c w).symm
    · exact hBx.trans (Polynomial.eval₂_X c w).symm
  apply Spec.preimage_injective
  change Spec.preimage f = Spec.preimage (Spec.map (CommRingCat.ofHom (standardBinaryLaurentReverse D)))
  rw [Spec.preimage_map]
  exact CommRingCat.hom_ext h

theorem actual_polynomial_open_overlap_both_Laurent_arrows {Y : Scheme.{u}}
    (l r : Spec (P D) ⟶ Y) [IsOpenImmersion l] [IsOpenImmersion r]
    (π : Y ⟶ Spec (CommRingCat.of D))
    (hl : l ≫ π = base D) (hr : r ≫ π = base D)
    (hOpen : l ⁻¹ᵁ r.opensRange = PrimeSpectrum.basicOpen (Polynomial.X : Polynomial D))
    (hReciprocal : ∀ (a b : Spec (T D) ⟶ Spec (P D)),
      a ≫ l = b ≫ r →
      (Spec.preimage a).hom Polynomial.X * (Spec.preimage b).hom Polynomial.X = 1) :
    ∃ e : Spec (T D) ≅ pullback l r,
      e.hom ≫ pullback.fst l r = L D ∧ e.hom ≫ pullback.snd l r = R D := by
  let _ : IsOpenImmersion (L D) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := P D) (Polynomial.X : Polynomial D)
  have h₀ : (L D).opensRange = PrimeSpectrum.basicOpen (Polynomial.X : Polynomial D) :=
    Scheme.Hom.opensRange_localizationAway (R := P D) (Polynomial.X : Polynomial D)
  have h₁ : (pullback.fst l r).opensRange = PrimeSpectrum.basicOpen (Polynomial.X : Polynomial D) :=
    (Scheme.Hom.opensRange_pullbackFst r l).trans hOpen
  have hRange : Set.range (L D) = Set.range (pullback.fst l r) :=
    congrArg (fun W : (Spec (P D)).Opens => (W : Set (Spec (P D)))) (h₀.trans h₁.symm)
  let e := IsOpenImmersion.isoOfRangeEq (L D) (pullback.fst l r) hRange
  have hEL : e.hom ≫ pullback.fst l r = L D :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hRange
  let a := e.hom ≫ pullback.fst l r
  let b := e.hom ≫ pullback.snd l r
  have hAB : a ≫ l = b ≫ r := by
    change (e.hom ≫ pullback.fst l r) ≫ l = (e.hom ≫ pullback.snd l r) ≫ r
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hB : b ≫ base D = L D ≫ base D := by
    calc
      _ = b ≫ (r ≫ π) := congrArg (fun z => b ≫ z) hr.symm
      _ = (b ≫ r) ≫ π := (Category.assoc _ _ _).symm
      _ = (a ≫ l) ≫ π := congrArg (fun z => z ≫ π) hAB.symm
      _ = a ≫ (l ≫ π) := Category.assoc _ _ _
      _ = a ≫ base D := congrArg (fun z => a ≫ z) hl
      _ = _ := congrArg (fun z => z ≫ base D) hEL
  have hRX := hReciprocal a b hAB
  rw [show a = L D from hEL] at hRX
  change (Spec.preimage (Spec.map (CommRingCat.ofHom
    (algebraMap (Polynomial D) (standardBinaryLaurentRing D))))).hom Polynomial.X *
      (Spec.preimage b).hom Polynomial.X = 1 at hRX
  rw [Spec.preimage_map] at hRX
  exact ⟨e,hEL,affine_polynomial_right_arrow_of_coeff_and_reciprocal D b hB hRX⟩

end EPI.ActualBinaryPolynomialOpenLaurent
