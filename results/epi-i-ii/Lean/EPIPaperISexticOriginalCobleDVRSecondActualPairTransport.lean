import EPIPaperISexticOriginalCobleDVRSecondAmbientCoverByCentralPairs

noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open BiranII EPIOneMarkedRees HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

private theorem map_euler_pair {S A : Type u} [CommRing S] [CommRing A]
    (e : S →+* A) (a b : S) :
    (Ideal.span (insert a (Set.singleton b))).map e =
      Ideal.span (insert (e a) (Set.singleton (e b))) := by
  have h₀ : e '' (insert a (Set.singleton b) : Set S) = insert (e a) (e '' Set.singleton b) :=
    Set.image_insert_eq
  have h₁ : e '' Set.singleton b = Set.singleton (e b) := Set.image_singleton
  exact (Ideal.map_span e _).trans (congrArg (fun t : Set A => Ideal.span t)
    (h₀.trans (congrArg (fun t : Set A => insert (e a) t) h₁)))

private theorem map_euler_regular {S A : Type u} [CommRing S] [CommRing A]
    (e : S →+* A) (he : Function.Bijective e) (a b : S)
    (hr : ∀ z : S, b*z ∈ Ideal.span (Set.singleton a) → z ∈ Ideal.span (Set.singleton a)) :
    ∀ x : A, e b*x ∈ Ideal.span (Set.singleton (e a)) → x ∈ Ideal.span (Set.singleton (e a)) := by
  intro x hx
  obtain ⟨z,rfl⟩ := he.surjective x
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp hx
  obtain ⟨v,rfl⟩ := he.surjective w
  have h : b*z=a*v := he.injective ((map_mul e b z).trans (hw.trans (map_mul e a v).symm))
  obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp (hr z (Ideal.mem_span_singleton.mpr ⟨v,h⟩))
  exact Ideal.mem_span_singleton.mpr ⟨e q,(congrArg e hq).trans (map_mul e a q)⟩

private theorem euler_second_nonzero {S T : Type u} [CommRing S] [CommRing T] [Nontrivial T]
    (q : S →+* T) (a b : S) (ha : q a = 0)
    (hr : ∀ z : S, b*z ∈ Ideal.span (Set.singleton a) → z ∈ Ideal.span (Set.singleton a)) :
    b ≠ 0 := by
  intro hb
  have hz : b*(1:S) ∈ Ideal.span (Set.singleton a) := by
    rw [mul_one,hb]
    exact (Ideal.span (Set.singleton a)).zero_mem
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (hr 1 hz)
  exact one_ne_zero ((map_one q).symm.trans ((congrArg q hw).trans
    ((map_mul q a w).trans (mul_eq_zero_of_left ha (q w)))))


variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

/-- Transport a native regular pair into the actual original first
family sections, retaining the chosen generator over the exact U. -/
theorem originalCobleDVRSecond_actualPair_of_ringIso
    (U : (originalCobleDVRFirstGlued K v).affineOpens)
    {S L : Type u} [CommRing S] [IsDomain S] [CommRing L] [Nontrivial L]
    (E : CommRingCat.of S ≅ Γ(originalCobleDVRFirstGlued K v,U.val))
    (q : S →+* L) (a b : S)
    (hI : (originalCobleDVRSecondCenter K v).ideal U =
      (Ideal.span (insert a (Set.singleton b))).map E.hom.hom)
    (hτ : E.hom.hom a = originalCobleDVRSecondAffineTau K v U)
    (ha : a ≠ 0) (hqA : q a = 0)
    (hg : ∀ z : S, b*z ∈ Ideal.span (Set.singleton a) → z ∈ Ideal.span (Set.singleton a))
    (ht : ∀ z : S, a*z ∈ Ideal.span (Set.singleton b) → z ∈ Ideal.span (Set.singleton b)) :
    ∃ r : OriginalCobleDVRSecondCentralPairIndex K v, ∃ h : r.U=U,
      cast (congrArg (fun V : (originalCobleDVRFirstGlued K v).affineOpens =>
        (Γ(originalCobleDVRFirstGlued K v,V.val) : Type u)) h) r.tg.val = E.hom.hom b := by
  let A := Γ(originalCobleDVRFirstGlued K v,U.val)
  let I := (originalCobleDVRSecondCenter K v).ideal U
  let e : S →+* A := E.hom.hom
  have he : Function.Bijective e := ConcreteCategory.bijective_of_isIso E.hom
  have hA : IsDomain A := Function.Injective.isDomain E.inv.hom
    (ConcreteCategory.bijective_of_isIso E.inv).injective
  have hI' : I = Ideal.span (insert (e a) (Set.singleton (e b))) :=
    hI.trans (map_euler_pair e a b)
  have hτI : e a ∈ I := (congrArg (fun L : Ideal A => e a∈L) hI').mpr
    (Ideal.subset_span (Set.mem_insert _ _))
  have hgI : e b ∈ I := (congrArg (fun L : Ideal A => e b∈L) hI').mpr
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  let t₀ : actualReesIndex I := ⟨e a,hτI,fun h => ha (he.injective (h.trans (map_zero e).symm))⟩
  let tg : actualReesIndex I := ⟨e b,hgI,fun h =>
    euler_second_nonzero q a b hqA hg (he.injective (h.trans (map_zero e).symm))⟩
  let r : OriginalCobleDVRSecondCentralPairIndex K v :=
    ⟨U,t₀,tg,hA,hτ,hI',map_euler_regular e he a b hg,map_euler_regular e he b a ht⟩
  exact ⟨r,rfl,rfl⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
