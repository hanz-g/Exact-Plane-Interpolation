import EPIPaperISexticOriginalCobleDVRGenericMarkedLocalReesCharts
import EPIPaperISexticOriginalCobleDVRGenericProjectiveMarkedProduct

/-! True cover of the original generic projective plane by the off-centre
open and the ten literal selected separator affines. Every point in
the actual centre is a real original mark, and that point is retained
by its own original separating polynomial. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory TopologicalSpace
open EPIOneMarkedRees
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev L := FractionRing (PowerSeries K)
private abbrev A := MvPolynomial (Fin 2) (L K)
private abbrev P := OriginalCobleDVRGenericPlane K
private abbrev C := originalCobleDVRGenericProjectiveCenter K v
private abbrev V := originalCobleDVRFirstGenericCentreComplement K v
private abbrev B (i : Fin 10) := OriginalCobleDVRGenericMarkedLocalRing K v i
private abbrev s (i : Fin 10) := originalCobleDVRGenericMarkedSeparator K v i
private abbrev u (i : Fin 10) := originalCobleDVRGenericMarkedLocalBaseArrow K v i
private abbrev a := originalCobleDVRGenericPlaneParameterization K
private abbrev m (i : Fin 10) := originalCobleDVRGenericMarkGraph K v i
private abbrev loc (i : Fin 10) := Spec.map (CommRingCat.ofHom (algebraMap (A K) (B K v i)))

attribute [local instance] originalCobleDVRGenericMarkedLocalBaseArrow_isOpenImmersion

theorem originalCobleDVRGenericMarkedLocalBaseArrow_contains_own_mark
    (i : Fin 10) (x : Spec (CommRingCat.of (L K))) :
    originalCobleDVRGenericProjectiveMark K v i x∈(u K v i).opensRange := by
  let z := m K v i x
  have hz : z∈(PrimeSpectrum.basicOpen (s K v i) : Set (PrimeSpectrum (A K))) := by
    change (s K v i)∉z.asIdeal
    intro hs
    change MvPolynomial.eval (markCoordinate (originalCobleDVRGenericMarks K v i))
      (s K v i)∈x.asIdeal at hs
    have hu : IsUnit (MvPolynomial.eval (markCoordinate (originalCobleDVRGenericMarks K v i))
        (s K v i)) :=
      isUnit_iff_ne_zero.mpr (originalCobleDVRGenericMarkedSeparator_eval_ne K v i)
    exact x.isPrime.ne_top (x.asIdeal.eq_top_of_isUnit_mem hs hu)
  have hRange : Set.range (loc K v i) =
      (PrimeSpectrum.basicOpen (s K v i) : Set (PrimeSpectrum (A K))) :=
    PrimeSpectrum.localization_away_comap_range (B K v i) (s K v i)
  have hIn : z∈Set.range (loc K v i) :=
    (congrArg (fun D : Set (PrimeSpectrum (A K)) => z∈D) hRange).mpr hz
  obtain ⟨y,hy⟩ := hIn
  have he : u K v i y = originalCobleDVRGenericProjectiveMark K v i x := by
    change (loc K v i≫a K) y=(m K v i≫a K) x
    exact (Scheme.Hom.comp_apply (loc K v i) (a K) y).trans
      ((congrArg (a K) hy).trans (Scheme.Hom.comp_apply (m K v i) (a K) x).symm)
  exact Scheme.Hom.mem_opensRange.mpr ⟨y,he⟩

theorem originalCobleDVRGenericMarkedLocalBaseCover :
    V K v ⊔ (⨆ i : Fin 10, (u K v i).opensRange) = ⊤ := by
  apply top_unique
  intro z _
  by_cases hz : z∈(C K v).support
  · obtain ⟨i,hi⟩ := originalCobleDVRGenericProjectiveCenter_support_has_mark K v z hz
    obtain ⟨x,hx⟩ := hi
    have hOwn := originalCobleDVRGenericMarkedLocalBaseArrow_contains_own_mark K v i x
    have h : z∈(u K v i).opensRange :=
      (congrArg (fun z : P K => z∈(u K v i).opensRange) hx).mp hOwn
    exact Or.inr (Opens.mem_iSup.mpr ⟨i,h⟩)
  · exact Or.inl ((originalCobleDVRFirstGenericCentreComplement_eq K v).ge hz)

end EPIPaperISexticProj.E0AlgebraicSpecialization
