import EPIPaperISexticOriginalCobleActualGammaABranchCofinalRationalRead

/-! A rational correction on the actual original Γ_A is its own
global affine coefficient once it has a section on an actual
principal neighborhood of each point. This uses a denominator ideal
and not a new affine model or any descent of module data. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
private abbrev A := CommRingCat.of (SrcA K)
private abbrev L := CommRingCat.of (RatFunc K)
private abbrev X := Spec (A K)
private abbrev D (d : SrcA K) : (X K).Opens := PrimeSpectrum.basicOpen d
private abbrev η := literalRatPointSource K

private def originalGammaRationalDenominatorIdeal (z : RatFunc K) : Ideal (SrcA K) where
  carrier := {d | ∃ h : SrcA K, η K h = η K d * z}
  zero_mem' := ⟨0,by rw [map_zero,zero_mul]⟩
  add_mem' := by
    rintro a b ⟨p,hp⟩ ⟨q,hq⟩
    refine ⟨p+q,?_⟩
    rw [map_add,map_add,hp,hq,add_mul]
  smul_mem' := by
    rintro a b ⟨p,hp⟩
    refine ⟨a*p,?_⟩
    change η K (a*p) = η K (a*b)*z
    rw [map_mul,map_mul,hp,mul_assoc]

private theorem originalGammaPrincipalRead_is_away (d : SrcA K) (hd : d ≠ 0)
    (z : Γ((D K d).toScheme,⊤)) :
    let B := CommRingCat.of (Localization.Away d)
    let h : IsUnit (η K d) := isUnit_iff_ne_zero.mpr fun e =>
      hd ((literalRatPointSource_injective K) (e.trans (map_zero (η K)).symm))
    (Scheme.ΓSpecIso (L K)).hom ((originalCobleActualGammaA_principal_generic K d hd).appTop z) =
      IsLocalization.Away.lift (S := ↥B) (g := η K) d h
        ((Scheme.ΓSpecIso B).hom ((basicOpenIsoSpecAway (R := A K) d).inv.appTop z)) := by
  let B := CommRingCat.of (Localization.Away d)
  let h : IsUnit (η K d) := isUnit_iff_ne_zero.mpr fun e =>
    hd ((literalRatPointSource_injective K) (e.trans (map_zero (η K)).symm))
  let f := IsLocalization.Away.lift (S := ↥B) (g := η K) d h
  let β : B ⟶ L K := CommRingCat.ofHom f
  let e := basicOpenIsoSpecAway (R := A K) d
  let g := originalCobleActualGammaA_principal_generic K d hd
  have hg : g ≫ e.hom = Spec.map β := (Category.assoc _ _ _).trans (by
    rw [e.inv_hom_id,Category.comp_id])
  have hr : e.hom.appTop ≫ g.appTop ≫ (Scheme.ΓSpecIso (L K)).hom =
      (Scheme.ΓSpecIso B).hom ≫ β := by
    rw [← Category.assoc,← Scheme.Hom.comp_appTop,hg]
    exact Scheme.ΓSpecIso_naturality β
  have he : e.inv.appTop ≫ e.hom.appTop = 𝟙 _ :=
    (Scheme.Hom.comp_appTop e.hom e.inv).symm.trans
      ((congrArg Scheme.Hom.appTop e.hom_inv_id).trans Scheme.Hom.id_appTop)
  have hz := ConcreteCategory.congr_hom hr (e.inv.appTop z)
  exact (congrArg (fun q => (Scheme.ΓSpecIso (L K)).hom (g.appTop q))
    (ConcreteCategory.congr_hom he z)).symm.trans hz

theorem originalCobleActualGammaA_all_local_rational_reads_yield_coefficient (x : RatFunc K)
    (h : ∀ q : PrimeSpectrum (SrcA K), ∃ (d : SrcA K) (hd : d ≠ 0),
      q ∈ D K d ∧ ∃ z : Γ((D K d).toScheme,⊤),
      (Scheme.ΓSpecIso (L K)).hom ((originalCobleActualGammaA_principal_generic K d hd).appTop z) = x) :
    ∃ a : SrcA K, η K a = x := by
  let I := originalGammaRationalDenominatorIdeal K x
  have hI : I = ⊤ := by
    by_contra H
    obtain ⟨m,hm,hIm⟩ := Ideal.exists_le_maximal I H
    let q : PrimeSpectrum (SrcA K) := ⟨m,hm.isPrime⟩
    obtain ⟨d,hd,hqd,z,hz⟩ := h q
    let B := CommRingCat.of (Localization.Away d)
    let hd' : IsUnit (η K d) := isUnit_iff_ne_zero.mpr fun e =>
      hd ((literalRatPointSource_injective K) (e.trans (map_zero (η K)).symm))
    let f : B →+* RatFunc K := IsLocalization.Away.lift (S := ↥B) (g := η K) d hd'
    let w : B := (Scheme.ΓSpecIso B).hom ((basicOpenIsoSpecAway (R := A K) d).inv.appTop z)
    have hw : f w = x := (originalGammaPrincipalRead_is_away K d hd z).symm.trans hz
    obtain ⟨⟨b,⟨p,hp⟩⟩,hb⟩ := IsLocalization.surj (Submonoid.powers d) w
    obtain ⟨n,rfl⟩ := hp
    have hf (a : SrcA K) : f (algebraMap (SrcA K) B a) = η K a :=
      IsLocalization.Away.lift_eq (S := ↥B) (g := η K) d hd' a
    have hRead : x * η K (d^n) = η K b := by
      have hh := congrArg f hb
      change f (w * algebraMap (SrcA K) B (d^n)) = f (algebraMap (SrcA K) B b) at hh
      rw [map_mul,hw,hf,hf] at hh
      exact hh
    have hDen : d^n ∈ I := ⟨b,hRead.symm.trans (mul_comm _ _)⟩
    have hdm : d ∈ m := hm.isPrime.mem_of_pow_mem n (hIm hDen)
    exact (PrimeSpectrum.mem_basicOpen d q).mp hqd hdm
  have h1 : (1 : SrcA K) ∈ I := (congrArg (fun J : Ideal (SrcA K) => (1 : SrcA K) ∈ J) hI).mpr
    (show (1 : SrcA K) ∈ (⊤ : Ideal (SrcA K)) from trivial)
  obtain ⟨a,ha⟩ := h1
  exact ⟨a,ha.trans (by rw [map_one,one_mul])⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
