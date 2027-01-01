import EPIPaperISexticOriginalCobleDVRCanonicalNativeGammaCartesian
import EPIPaperISexticOriginalCobleOldCanonicalNativeResidual
import EPIPaperISexticOriginalCobleOldReesGammaARadius

/-! The real whole-Γ_A conductor chart carries the actual pair (τ,g).
The old residual and F+τH equation are in the exact original native
Rees ring, before any choice of alternative affine coordinates. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open EPIOneMarkedRees HomogeneousLocalization
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

private theorem kernel_comp_span_two {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (r : R →+* S) (φ : S →+* T) (a g : R) (b : S) (hr : Function.Surjective r)
    (hK : RingHom.ker r = Ideal.span (Set.singleton a))
    (hφ : RingHom.ker φ = Ideal.span (Set.singleton b)) (hg : r g = b) :
    RingHom.ker (φ.comp r) = Ideal.span (insert a (Set.singleton g)) := by
  have hC : RingHom.ker (φ.comp r) = (Ideal.span (Set.singleton b)).comap r :=
    (RingHom.comap_ker φ r).symm.trans (congrArg (fun J => J.comap r) hφ)
  rw [hC]
  apply le_antisymm
  · intro x hx
    change r x ∈ Ideal.span (Set.singleton b) at hx
    obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp hx
    obtain ⟨z,hz⟩ := hr y
    have hzero : r (x-g*z) = 0 := by rw [map_sub,map_mul,hg,hz,hy,sub_self]
    have hmem : x-g*z ∈ Ideal.span (Set.singleton a) :=
      (congrArg (fun J : Ideal R => x-g*z ∈ J) hK).mp (RingHom.mem_ker.mpr hzero)
    obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp hmem
    apply Ideal.mem_span_pair.mpr
    refine ⟨w,z,?_⟩
    rw [mul_comm w a, ← hw, mul_comm z g, sub_add_cancel]
  · apply Ideal.span_le.mpr
    intro x hx
    obtain he | he := Set.mem_insert_iff.mp hx
    · subst x
      have ha : a ∈ RingHom.ker r := (congrArg (fun J : Ideal R => a ∈ J) hK).mpr
        (Ideal.mem_span_singleton_self a)
      change r a ∈ Ideal.span (Set.singleton b)
      rw [RingHom.mem_ker.mp ha]
      exact zero_mem _
    · have he' : x=g := Set.mem_singleton_iff.mp he
      subst x
      change r g ∈ Ideal.span (Set.singleton b)
      rw [hg]
      exact Ideal.mem_span_singleton_self b

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev J₀ := OriginalCobleOldCoordinateCenter K
private abbrev ρ := MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))
private abbrev d (t : actualReesIndex (J K v)) :=
  originalCobleDVRSelectedReesDenominator K v t (1 : Plane K)
private abbrev hd (t : actualReesIndex (J K v)) :=
  originalCobleDVRSelectedReesDenominator_degree K v t (1 : Plane K)
private abbrev B (t : actualReesIndex (J K v)) := Away (reesAlgebra.grade (J K v)) (d K v t)
private abbrev β (t : actualReesIndex (J K v)) : Plane K →+* B K v t :=
  originalCobleDVRReesAwayCoeff K v (d K v t)
private abbrev β₀ (s : actualReesIndex (J₀ K)) : Poly₂ K →+* actualReesChart (J₀ K) s :=
  originalCobleOldReesAwayCoeff K (actualReesMonomial (J₀ K) s)
private abbrev fixedLift : Poly₂ K →+* Plane K :=
  MvPolynomial.map (σ := Fin 2) (PowerSeries.C : K →+* PowerSeries K)
private abbrev F := fixedLift K (literalOriginalY0Equation K)
private abbrev τ (t : actualReesIndex (J K v)) :=
  β K v t (MvPolynomial.C (PowerSeries.X : PowerSeries K))

variable (s : actualReesIndex (J₀ K)) (t : actualReesIndex (J K v))
variable (ht : (ρ K) t.val = s.val)

theorem originalCobleDVRCanonicalNativeChartReduction_surj :
    Function.Surjective (originalCobleDVRCanonicalNativeChartReduction K v s t ht) := by
  unfold originalCobleDVRCanonicalNativeChartReduction
  exact (RingEquiv.surjective _).comp
    (Away.map_surjective (originalCobleDVRMarkedReesCut_surjective K v) (hd K v t))

theorem originalCobleDVRCanonicalNativeChartReduction_ker :
    RingHom.ker (originalCobleDVRCanonicalNativeChartReduction K v s t ht) =
      Ideal.span (Set.singleton (τ K v t)) := by
  unfold originalCobleDVRCanonicalNativeChartReduction
  refine (RingHom.ker_comp_of_injective _ ?_).trans
    (originalCobleDVRReesAwayCut_kernel K v (hd K v t))
  exact RingEquiv.injective _

omit [CharZero K] [IsAlgClosed K] in
private theorem original_dvrCanonical_const_specializes (p : Poly₂ K) : (ρ K) (fixedLift K p) = p := by
  let e := (ρ K).comp (fixedLift K)
  have h : e = RingHom.id (Poly₂ K) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change (ρ K) (fixedLift K (MvPolynomial.C c)) = MvPolynomial.C c
      simp only [ρ,fixedLift,MvPolynomial.map_C,PowerSeries.constantCoeff_C]
    · intro i
      change (ρ K) (fixedLift K (MvPolynomial.X i)) = MvPolynomial.X i
      simp only [ρ,fixedLift,MvPolynomial.map_X]
  exact RingHom.congr_fun h p

theorem originalCobleDVRCanonicalNativeGamma_residual_and_regular_pair
    (hn : originalCobleAffineNormalizationFromPlane K s.val ≠ 0)
    (hp : (J₀ K).map (originalCobleAffineNormalizationFromPlane K) =
      Ideal.span (Set.singleton (originalCobleAffineNormalizationFromPlane K s.val))) :
    let I := RingHom.ker (originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp)
    let a := τ K v t
    let u := β K v t t.val
    ∃ g H : B K v t, I = Ideal.span (insert a (Set.singleton g)) ∧
      (∀ z : B K v t, g*z ∈ Ideal.span (Set.singleton a) → z ∈ Ideal.span (Set.singleton a)) ∧
      β K v t (F K) - u^2*g = a*H ∧
      originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp u =
        originalCobleAffineNormalizationFromPlane K s.val := by
  let r := originalCobleDVRCanonicalNativeChartReduction K v s t ht
  let φ := originalCobleConductorReesChartRingHom K s hn hp
  let u := β K v t t.val
  let a := τ K v t
  let f := β K v t (F K)
  let D : Ideal (B K v t) := Ideal.span (Set.singleton a)
  have hR : Function.Surjective r := originalCobleDVRCanonicalNativeChartReduction_surj K v s t ht
  have hK : RingHom.ker r = D := originalCobleDVRCanonicalNativeChartReduction_ker K v s t ht
  obtain ⟨b,hbreg,hb,hbF⟩ := originalCobleOldCanonicalNativeResidual K s hn hp
  obtain ⟨g,hg⟩ := hR b
  have hu : r u = β₀ K s s.val :=
    (originalCobleDVRCanonicalNativeChartReduction_coeff K v s t ht t.val).trans
      (congrArg (β₀ K s) ht)
  have hf : r f = β₀ K s (literalOriginalY0Equation K) :=
    (originalCobleDVRCanonicalNativeChartReduction_coeff K v s t ht (F K)).trans
      (congrArg (β₀ K s) (original_dvrCanonical_const_specializes K (literalOriginalY0Equation K)))
  have hprod : r (u^2*g) = ((r u)^2)*(r g) :=
    (map_mul r (u^2) g).trans
      (congrArg (fun y : actualReesChart (J₀ K) s => y*r g) (map_pow r u 2))
  have hrhs : r (u^2*g) = (β₀ K s s.val)^2*b :=
    hprod.trans (congrArg₂ (fun y z : actualReesChart (J₀ K) s => y^2*z) hu hg)
  have hz : r (f-u^2*g) = 0 :=
    (map_sub r f (u^2*g)).trans
      ((congrArg₂ (fun y z : actualReesChart (J₀ K) s => y-z) hf hrhs).trans (sub_eq_zero.mpr hbF))
  have hz' : f-u^2*g ∈ D :=
    (congrArg (fun I : Ideal (B K v t) => f-u^2*g ∈ I) hK).mp (RingHom.mem_ker.mpr hz)
  obtain ⟨H,hH⟩ := Ideal.mem_span_singleton.mp hz'
  refine ⟨g,H,kernel_comp_span_two r φ a g b hR hK hb hg,?_,hH,?_⟩
  · intro z hz
    have hgz : r (g*z) = 0 :=
      RingHom.mem_ker.mp ((congrArg (fun I : Ideal (B K v t) => g*z ∈ I) hK).mpr hz)
    have hzero : r z = 0 :=
      hbreg ((congrArg (fun w => w*r z) hg.symm).trans ((map_mul r g z).symm.trans
        (hgz.trans (mul_zero b).symm)))
    exact (congrArg (fun I : Ideal (B K v t) => z ∈ I) hK).mp (RingHom.mem_ker.mpr hzero)
  · exact (congrArg φ hu).trans (originalCobleOldReesGammaCoeff_radius_on_ring K s hn hp)

end EPIPaperISexticProj.E0AlgebraicSpecialization
