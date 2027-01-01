import EPIPaperISexticOriginalCobleActualABranchRationalGerm

/-! An actual rational function from the ordered branch localization is
represented on a principal neighbourhood in the original affine A chart.
Its value is measured by the literal generic point factoring through that
actual open subscheme. No ad hoc chart coefficient ring is substituted. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev A := CommRingCat.of (SrcA K)
private abbrev L := CommRingCat.of (RatFunc K)
private abbrev F := literalRatPointSource K
private abbrev P := originalCobleActualABranchPrime K
private abbrev H := originalCobleActualABranchGermRational K

theorem originalCobleActualABranch_rational_has_section_on_basicOpen
    (j : ActualE0BranchIndex) (sx : Localization.AtPrime (P K j).asIdeal) :
    ∃ (d : SrcA K), P K j ∈ PrimeSpectrum.basicOpen d ∧
      let U : (Spec (A K)).Opens := PrimeSpectrum.basicOpen d
      ∃ (g : Spec (L K) ⟶ U.toScheme) (s : Γ(U.toScheme,⊤)),
        g ≫ U.ι = Spec.map (CommRingCat.ofHom (F K)) ∧
          (Scheme.ΓSpecIso (L K)).hom (g.appTop s) = H K j sx := by
  let q := P K j
  let T := Localization.AtPrime q.asIdeal
  obtain ⟨a,d,hs⟩ := IsLocalization.exists_mk'_eq q.asIdeal.primeCompl sx
  let ρ : SrcA K →+* RatFunc K := F K
  let φ : T →+* RatFunc K := H K j
  let d₀ : SrcA K := d
  let U : (Spec (A K)).Opens := PrimeSpectrum.basicOpen d₀
  have hU : q ∈ U := d.property
  have hd0 : d₀ ≠ 0 := by
    intro e
    apply d.property
    change d₀ ∈ q.asIdeal
    rw [e]
    exact q.asIdeal.zero_mem
  have hd : ρ d₀ ≠ 0 := fun e => hd0 ((literalRatPointSource_injective K) (e.trans (map_zero ρ).symm))
  let W := CommRingCat.of (Localization.Away d₀)
  let k : W →+* RatFunc K := IsLocalization.Away.lift (S := ↥W) (g := ρ) d₀ (isUnit_iff_ne_zero.mpr hd)
  let kcat : W ⟶ L K := CommRingCat.ofHom k
  let ι : A K ⟶ W := CommRingCat.ofHom (algebraMap (SrcA K) (↥W))
  let e : U.toScheme ≅ Spec W := basicOpenIsoSpecAway (R := A K) d₀
  let g : Spec (L K) ⟶ U.toScheme := Spec.map kcat ≫ e.inv
  have hk (x : SrcA K) : k (algebraMap (SrcA K) (↥W) x) = ρ x :=
    IsLocalization.Away.lift_eq (S := ↥W) (g := ρ) d₀ (isUnit_iff_ne_zero.mpr hd) x
  have hφ (x : SrcA K) : φ (algebraMap (SrcA K) T x) = ρ x :=
    originalCobleActualABranchGermRational_algebraMap K j x
  let δ : Submonoid.powers d₀ := ⟨d₀,Submonoid.mem_powers _⟩
  let u : W := IsLocalization.mk' (↥W) a δ
  have hW : u * algebraMap (SrcA K) (↥W) d₀ = algebraMap (SrcA K) (↥W) a :=
    IsLocalization.mk'_spec (↥W) a δ
  have hT : sx * algebraMap (SrcA K) T d₀ = algebraMap (SrcA K) T a :=
    (congrArg (fun x : T => x * algebraMap (SrcA K) T d₀) hs.symm).trans
      (IsLocalization.mk'_spec T a d)
  have hkr : k u * ρ d₀ = ρ a :=
    (congrArg (fun x : RatFunc K => k u*x) (hk d₀).symm).trans
      ((map_mul k _ _).symm.trans ((congrArg (fun x : W => k x) hW).trans (hk a)))
  have hsr : φ sx * ρ d₀ = ρ a :=
    (congrArg (fun x : RatFunc K => φ sx*x) (hφ d₀).symm).trans
      ((map_mul φ _ _).symm.trans ((congrArg φ hT).trans (hφ a)))
  have hValue : k u = φ sx := mul_right_cancel₀ hd (hkr.trans hsr.symm)
  have hScal : ι ≫ kcat = CommRingCat.ofHom ρ := by
    apply CommRingCat.hom_ext
    exact RingHom.ext hk
  have he : e.hom ≫ Spec.map ι = U.ι := basicOpenIsoSpecAway_hom_SpecMap (R := A K) d₀
  have he' : e.inv ≫ U.ι = Spec.map ι :=
    (congrArg (fun f => e.inv ≫ f) he.symm).trans (e.inv_hom_id_assoc _)
  have hLeg : g ≫ U.ι = Spec.map (CommRingCat.ofHom ρ) :=
    (Category.assoc _ _ _).trans ((congrArg (fun f => Spec.map kcat ≫ f) he').trans
      ((Spec.map_comp ι kcat).symm.trans (congrArg Spec.map hScal)))
  have hIso : g ≫ e.hom = Spec.map kcat :=
    (Category.assoc _ _ _).trans (by rw [e.inv_hom_id,Category.comp_id])
  let uTop := (Scheme.ΓSpecIso W).inv u
  let s : Γ(U.toScheme,⊤) := e.hom.appTop uTop
  have hMap : e.hom.appTop ≫ g.appTop = (Spec.map kcat).appTop :=
    (Scheme.Hom.comp_appTop g e.hom).symm.trans (congrArg Scheme.Hom.appTop hIso)
  have hRead : g.appTop s = (Spec.map kcat).appTop uTop :=
    ConcreteCategory.congr_hom hMap uTop
  have hNat : (Scheme.ΓSpecIso (L K)).hom ((Spec.map kcat).appTop uTop) = k u :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality kcat) uTop).trans
      (congrArg (fun z : W => k z) (ConcreteCategory.congr_hom (Scheme.ΓSpecIso W).inv_hom_id u))
  exact ⟨d₀,hU,g,s,hLeg,
    (congrArg (fun z => (Scheme.ΓSpecIso (L K)).hom z) hRead).trans (hNat.trans hValue)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
