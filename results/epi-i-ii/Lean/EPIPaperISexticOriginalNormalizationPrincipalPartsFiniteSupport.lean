import EPIPaperISexticOriginalNormalizationPrincipalPartsGenericSupport
import EPIPaperISexticOriginalSchematicImage
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-! The original global principal-parts section is supported at finitely
many points. We use the two true charts of the original binary Proj and
the original finite dominant map; the principal-parts sheaf itself need
not have finite support. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped AlgebraicGeometry Polynomial

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

private theorem closedPID_omitting_zero_finite
    (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (Z : Set (PrimeSpectrum R)) (hZ : IsClosed Z) (h0 : (⊥ : PrimeSpectrum R) ∉ Z) :
    Z.Finite := by
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z).mp hZ
  have hI0 : I ≠ ⊥ := by
    intro e
    apply h0
    rw [hI, e]
    exact (PrimeSpectrum.mem_zeroLocus _ _).2 (show (⊥ : Ideal R) ≤ _ from bot_le)
  have hinj : Function.Injective (PrimeSpectrum.asIdeal (R := R)) := @PrimeSpectrum.ext _ _
  refine Set.Finite.of_finite_image (f := PrimeSpectrum.asIdeal) ?_ hinj.injOn
  refine (Ideal.finite_minimalPrimes_of_isNoetherianRing R I).subset ?_
  rintro J ⟨x, hx, rfl⟩
  have hxZ : x ∈ PrimeSpectrum.zeroLocus (I : Set R) :=
    (congrArg (fun W : Set (PrimeSpectrum R) => x ∈ W) hI).mp hx
  have hxI : I ≤ x.asIdeal := (PrimeSpectrum.mem_zeroLocus x _).1 hxZ
  let _ : x.asIdeal.IsPrime := x.isPrime
  obtain ⟨p, hp, hpx⟩ := Ideal.exists_minimalPrimes_le hxI
  have hp' : I.IsMinimalPrime p := hp
  let _ : p.IsPrime := hp'.isPrime
  have hp0 : p ≠ ⊥ := by
    intro ep
    exact hI0 (le_bot_iff.mp ((congrArg (fun q : Ideal R => I ≤ q) ep).mp hp'.le))
  have hm : p.IsMaximal := _root_.IsPrime.to_maximal_ideal hp0
  have e : p = x.asIdeal := hm.eq_of_le x.isPrime.ne_top hpx
  exact (congrArg (fun q : Ideal R => q ∈ I.minimalPrimes) e).mp hp

variable (K : Type u) [Field K]
private abbrev P := Proj (grade K)
private abbrev Q := LiteralSexticQuotientProj K

set_option backward.isDefEq.respectTransparency false in
theorem originalBinaryProj_closed_omitting_generic_finite
    (Z : Set (P K)) (hZ : IsClosed Z) (hη : genericPoint (P K) ∉ Z) :
    Z.Finite := by
  let B (i : Fin 2) := CommRingCat.of (Std K (Fin 2) i)
  let j (i : Fin 2) := literalOriginalSourceStandardInclusion K i
  let T (i : Fin 2) : Set (Spec (B i)) := (fun x => j i x) ⁻¹' Z
  have hfin (i : Fin 2) : (T i).Finite := by
    let e := literalOriginalSourceStandardRingIso K i
    let _ : IsDomain (B i) := Function.Injective.isDomain e.symm.toRingHom e.symm.injective
    let _ : IsPrincipalIdealRing (B i) := IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
    have hcl : IsClosed (T i) := hZ.preimage (j i).continuous
    have hmap : j i (⊥ : PrimeSpectrum (B i)) = genericPoint (P K) :=
      (congrArg (j i) (genericPoint_eq_bot_of_affine (B i)).symm).trans
        (genericPoint_eq_of_isOpenImmersion (j i))
    have hn : (⊥ : PrimeSpectrum (B i)) ∉ T i :=
      fun h => hη ((congrArg (fun x : P K => x ∈ Z) hmap).mp h)
    exact closedPID_omitting_zero_finite (B i) (T i) hcl hn
  have hin : Z ⊆ ⋃ i : Fin 2, (fun x : Spec (B i) => j i x) '' T i := by
    intro z hz
    obtain ⟨i, x, hx⟩ := literalOriginalSourceStandard_hits K z
    exact Set.mem_iUnion.mpr ⟨i, x, (congrArg (fun v : P K => v ∈ Z) hx).mpr hz, hx⟩
  exact (Set.finite_iUnion fun i => (hfin i).image (fun x : Spec (B i) => j i x)).subset hin

set_option backward.isDefEq.respectTransparency false in
theorem originalSextic_closed_omitting_generic_finite
    (Z : Set (Q K)) (hZ : IsClosed Z) (hη : genericPoint (Q K) ∉ Z) :
    Z.Finite := by
  let f := literalSexticOriginalToQuotient K
  let _ : IsFinite f := literalSexticOriginalToQuotient_isFinite K
  let _ : IsDominant f := literalSexticOriginalToQuotient_dominant K
  let T : Set (P K) := (fun x => f x) ⁻¹' Z
  have hcl : IsClosed T := hZ.preimage f.continuous
  have hnot : genericPoint (P K) ∉ T :=
    fun h => hη ((congrArg (fun y : Q K => y ∈ Z)
      (literalSexticOriginalToQuotient_mapsGeneric K)).mp h)
  have hr : Set.range (fun x : P K => f x) = Set.univ :=
    f.isClosedMap.isClosed_range.closure_eq.symm.trans f.denseRange.closure_range
  refine ((originalBinaryProj_closed_omitting_generic_finite K T hcl hnot).image
    (fun x : P K => f x)).subset ?_
  intro y hy
  obtain ⟨x, e⟩ := (congrArg (fun V : Set (Q K) => y ∈ V) hr).mpr (Set.mem_univ y)
  exact ⟨x, (congrArg (fun z : Q K => z ∈ Z) e).mpr hy, e⟩

set_option backward.isDefEq.respectTransparency false in
theorem originalNormalizationPrincipalParts_global_section_finiteSupport
    (s : (originalNormalizationPrincipalPartsSheaf K).obj.obj (op ⊤)) :
    {y : Q K | TopCat.Presheaf.germ (originalNormalizationPrincipalPartsSheaf K).obj
      ⊤ y (Set.mem_univ y) s ≠ 0}.Finite := by
  let F := (originalNormalizationPrincipalPartsSheaf K).obj
  obtain ⟨V, hηV, hV⟩ :=
    originalNormalizationPrincipalParts_global_section_vanishes_near_generic K s
  let i : V ⟶ (⊤ : (Q K).Opens) := homOfLE le_top
  have hs : F.map i.op s = 0 := hV
  change genericPoint (Q K) ∈ V at hηV
  have hηnot : genericPoint (Q K) ∉ (V : Set (Q K))ᶜ := by
    intro hc
    exact (show genericPoint (Q K) ∉ V from hc) hηV
  refine (originalSextic_closed_omitting_generic_finite K (V : Set (Q K))ᶜ
    V.isOpen.isClosed_compl hηnot).subset ?_
  intro y hy
  change y ∉ V
  intro hyV
  have hh : TopCat.Presheaf.germ F V y hyV (F.map i.op s) =
      TopCat.Presheaf.germ F ⊤ y (Set.mem_univ y) s :=
    TopCat.Presheaf.germ_res_apply F i y hyV s
  have hz : TopCat.Presheaf.germ F V y hyV 0 = 0 :=
    (AddCommGrpCat.Hom.hom (TopCat.Presheaf.germ F V y hyV)).map_zero
  exact hy (hh.symm.trans ((congrArg (fun a => TopCat.Presheaf.germ F V y hyV a) hs).trans hz))

end EPIPaperISexticProj
