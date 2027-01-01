import EPIPaperISexticOriginalCobleDVRSecondSelectedRegularPair
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! The two genuine degree-one opens cover the local second relative Proj
at the same selected affine U. This neither covers all first-family
affines nor constructs a global second blow-up. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open EPIOneMarkedRees EPIOneMarkedRees.Overlap
open scoped AlgebraicGeometry

universe u

theorem actualRees_pair_opens_cover {A : Type u} [CommRing A] (I : Ideal A)
    (a b : A) (hI : Ideal.span ({a,b} : Set A) = I)
    (ha : a ∈ I) (hb : b ∈ I) :
    Proj.basicOpen (reesAlgebra.grade I) (reesAlgebra.monomialDegreeOne ha) ⊔
      Proj.basicOpen (reesAlgebra.grade I) (reesAlgebra.monomialDegreeOne hb) = ⊤ := by
  let s : Bool → A := fun q => Bool.rec a b q
  have hr : Set.range s = ({a,b} : Set A) := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨j,rfl⟩
      cases j
      · exact Set.mem_insert a (Set.singleton b)
      · exact Set.mem_insert_of_mem a (Set.mem_singleton b)
    · intro hx
      obtain hx | hx := Set.mem_insert_iff.mp hx
      · exact ⟨false,hx.symm⟩
      · exact ⟨true,(Set.mem_singleton_iff.mp hx).symm⟩
  have hs : Ideal.span (Set.range s) = I := (congrArg Ideal.span hr).trans hI
  let F : Bool → reesAlgebra I := fun j =>
    reesAlgebra.monomialDegreeOne (hs ▸ Ideal.subset_span ⟨j,rfl⟩ : s j ∈ I)
  have hspan : (HomogeneousIdeal.irrelevant (reesAlgebra.grade I)).toIdeal ≤ Ideal.span (Set.range F) :=
    (reesAlgebra.irrelevant_eq_span_monomialDegreeOne hs).le
  have htop : (⨆ j, Proj.basicOpen (reesAlgebra.grade I) (F j)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (reesAlgebra.grade I) F hspan
  apply top_unique
  refine htop.ge.trans (iSup_le ?_)
  intro j
  cases j
  · exact le_sup_left
  · exact le_sup_right

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
local notation "First" => originalCobleDVRFirstGlued K v
local notation "Jold" => OriginalCobleOldCoordinateCenter K
local notation "tau" U:arg => originalCobleDVRSecondAffineTau K v U

theorem originalCobleDVRSecondSelected_nativeCover
    (i : Fin 10) (b : Fin 2) (t₀ : actualReesIndex Jold) (s₀ : Poly₂ K)
    (hs : s₀ ≠ 0) (ht : t₀.val = s₀ * markedGenerator (originalCobleAffineOrderedMark K i) b)
    (hI : (Jold).map (algebraMap (Poly₂ K) (Localization.Away s₀)) =
      (markedIdeal (originalCobleAffineOrderedMark K i)).map (algebraMap (Poly₂ K) (Localization.Away s₀)))
    (hKeep : IsCoprime (markedIdeal (originalCobleAffineOrderedMark K i))
      (Ideal.span (Set.singleton s₀))) :
    ∃ U : (First).affineOpens,
      (originalCobleDVROldToFirst K v) ⁻¹ᵁ U.val = (originalCobleOldSeparatorAffineOpen K t₀ s₀).val ∧
      let I := (originalCobleDVRSecondCenter K v).ideal U
      ∃ g : Γ(First,U.val), ∃ tτ tg : actualReesIndex I, tτ.val = tau U ∧ tg.val = g ∧
        Proj.basicOpen (reesAlgebra.grade I) (actualReesMonomial I tτ) ⊔
          Proj.basicOpen (reesAlgebra.grade I) (actualReesMonomial I tg) = ⊤ := by
  obtain ⟨_,_,U,_,hV,_hD,hτ,g,hg,hJ,_hr⟩ :=
    originalCobleDVRSecondSelected_regularPair K v i b t₀ s₀ hs ht hI hKeep
  let I := (originalCobleDVRSecondCenter K v).ideal U
  have hJ' : I = Ideal.span ({tau U,g} : Set Γ(First,U.val)) := hJ
  have hτmem : tau U ∈ I :=
    (congrArg (fun J : Ideal Γ(First,U.val) => tau U ∈ J) hJ').mpr
      (Ideal.subset_span (Set.mem_insert (tau U) (Set.singleton g)))
  have hgmem : g ∈ I :=
    (congrArg (fun J : Ideal Γ(First,U.val) => g ∈ J) hJ').mpr
      (Ideal.subset_span (Set.mem_insert_of_mem (tau U) (Set.mem_singleton g)))
  let tτ : actualReesIndex I := ⟨tau U,hτmem,hτ⟩
  let tg : actualReesIndex I := ⟨g,hgmem,hg⟩
  exact ⟨U,hV,g,tτ,tg,rfl,rfl,actualRees_pair_opens_cover I (tau U) g hJ.symm hτmem hgmem⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
