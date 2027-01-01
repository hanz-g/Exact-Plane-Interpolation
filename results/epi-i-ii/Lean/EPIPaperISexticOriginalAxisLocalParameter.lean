import EPIPaperISexticOriginalAxisSlopeFactor
import EPIPaperISexticOriginalAxisPrincipalChart
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! Compute the maximal ideal in the actual named quotient chart, not in a
substitute affine model. Only the proved polynomial write and its residue
and relation readbacks are needed: no hypothesized chart equivalence. -/
noncomputable section
namespace EPIPaperISexticProj

universe u
variable (K : Type u) [Field K]

private theorem literalAxisOrigin_ker :
    (literalOriginalAxisOrigin K).ker =
      Ideal.span (Set.range (MvPolynomial.X (σ := Fin 2) (R := K))) := by
  classical
  let e : AffPlane K →ₐ[K] AffPlane K :=
    MvPolynomial.aeval (fun j : Fin 2 =>
      if j ∈ (Set.univ : Set (Fin 2))ᶜ then MvPolynomial.X j else 0)
  have he : e.toRingHom =
      (MvPolynomial.C (σ := Fin 2) (R := K)).comp (literalOriginalAxisOrigin K) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change e (MvPolynomial.C c) = MvPolynomial.C (literalOriginalAxisOrigin K (MvPolynomial.C c))
      rw [show e (MvPolynomial.C c) = algebraMap K (AffPlane K) c from MvPolynomial.aeval_C _ _,
        MvPolynomial.algebraMap_eq, literalOriginalAxisOrigin, MvPolynomial.constantCoeff_C]
    · intro j
      change e (MvPolynomial.X j) = MvPolynomial.C (literalOriginalAxisOrigin K (MvPolynomial.X j))
      rw [show e (MvPolynomial.X j) =
          (if j ∈ (Set.univ : Set (Fin 2))ᶜ then MvPolynomial.X j else 0) from
          MvPolynomial.aeval_X _ _]
      simp [literalOriginalAxisOrigin]
  have hs := MvPolynomial.span_X_image_eq_ker_aeval_ite_mem (R := K) (Set.univ : Set (Fin 2))
  change Ideal.span (MvPolynomial.X '' (Set.univ : Set (Fin 2))) = e.toRingHom.ker at hs
  rw [Set.image_univ] at hs
  rw [hs, he]
  ext p
  rw [RingHom.mem_ker, RingHom.mem_ker, RingHom.comp_apply]
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    exact MvPolynomial.C_injective (Fin 2) K (h.trans (map_zero MvPolynomial.C).symm)

variable [CharZero K] (b : Bool)

def literalOriginalAxisNamedPrime : PrimeSpectrum (LiteralOriginalAxisNamedChart K b) :=
  ⟨(literalOriginalAxisNamedOrigin K b).ker, RingHom.ker_isPrime (literalOriginalAxisNamedOrigin K b)⟩

abbrev LiteralOriginalAxisLocal :=
  Localization.AtPrime (literalOriginalAxisNamedPrime K b).asIdeal

def literalOriginalAxisLocalWrite : AffPlane K →+* LiteralOriginalAxisLocal K b :=
  (algebraMap (LiteralOriginalAxisNamedChart K b) (LiteralOriginalAxisLocal K b)).comp
    (literalOriginalAxisPolynomialToChart K b)

private theorem literalOriginalAxisLocal_maximal_all_coordinates :
    IsLocalRing.maximalIdeal (LiteralOriginalAxisLocal K b) =
      Ideal.span (Set.range (fun j : Fin 2 => literalOriginalAxisLocalWrite K b (MvPolynomial.X j))) := by
  let R := LiteralOriginalAxisNamedChart K b
  let L := LiteralOriginalAxisLocal K b
  let f : AffPlane K →+* R := literalOriginalAxisPolynomialToChart K b
  let p := (literalOriginalAxisNamedPrime K b).asIdeal
  let a : R →+* L := algebraMap R L
  have hp : p.comap f = Ideal.span (Set.range (MvPolynomial.X (σ := Fin 2) (R := K))) := by
    rw [← literalAxisOrigin_ker K]
    ext x
    change f x ∈ (literalOriginalAxisNamedOrigin K b).ker ↔
      x ∈ (literalOriginalAxisOrigin K).ker
    rw [RingHom.mem_ker, RingHom.mem_ker]
    rw [show literalOriginalAxisNamedOrigin K b (f x) = literalOriginalAxisOrigin K x from
      literalOriginalAxisNamedOrigin_polynomial K b x]
  have hp' : (Ideal.span (Set.range (MvPolynomial.X (σ := Fin 2) (R := K)))).map f = p := by
    rw [← hp]
    exact Ideal.map_comap_of_surjective f (literalOriginalAxisPolynomialToChart_surjective K b) p
  have ha : p.map a = IsLocalRing.maximalIdeal L :=
    Localization.AtPrime.map_eq_maximalIdeal
  calc
    IsLocalRing.maximalIdeal L = p.map a := ha.symm
    _ = ((Ideal.span (Set.range (MvPolynomial.X (σ := Fin 2) (R := K)))).map f).map a :=
      congrArg (fun I : Ideal R => I.map a) hp'.symm
    _ = Ideal.span (Set.range ((a.comp f) ∘ (MvPolynomial.X (σ := Fin 2) (R := K)))) := by
      rw [Ideal.map_map, Ideal.map_span]
      apply congrArg (fun s : Set L => Ideal.span s)
      ext x
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, hj⟩
        exact ⟨j, hj⟩
      · rintro ⟨j, hj⟩
        exact ⟨MvPolynomial.X j, ⟨j, rfl⟩, hj⟩

private theorem literalOriginalAxisLocal_slope_unit :
    IsUnit (literalOriginalAxisLocalWrite K b (literalOriginalAxisSlopeFactor K b)) := by
  let R := LiteralOriginalAxisNamedChart K b
  let L := LiteralOriginalAxisLocal K b
  let p := (literalOriginalAxisNamedPrime K b).asIdeal
  let u : R := literalOriginalAxisPolynomialToChart K b (literalOriginalAxisSlopeFactor K b)
  have hu : u ∉ p := by
    intro h
    change u ∈ (literalOriginalAxisNamedOrigin K b).ker at h
    have hz := RingHom.mem_ker.mp h
    have hread := literalOriginalAxisNamedOrigin_polynomial K b (literalOriginalAxisSlopeFactor K b)
    exact literalOriginalAxisSlopeFactor_origin_ne_zero K b (hread.symm.trans hz)
  show IsUnit (algebraMap R L u)
  exact IsLocalization.map_units L (⟨u, hu⟩ : p.primeCompl)

private theorem literalOriginalAxisLocal_relation :
    let w := literalOriginalAxisLocalWrite K b
    (w (MvPolynomial.X (1 : Fin 2)))^(literalOriginalAxisContactPred b + 1) +
      w (MvPolynomial.X (0 : Fin 2)) * w (literalOriginalAxisSlopeFactor K b) = 0 := by
  let w := literalOriginalAxisLocalWrite K b
  have h0 : w (literalOriginalAxisEquation K b) = 0 := by
    change algebraMap (LiteralOriginalAxisNamedChart K b) (LiteralOriginalAxisLocal K b)
      (literalOriginalAxisPolynomialToChart K b (literalOriginalAxisEquation K b)) = 0
    rw [literalOriginalAxisPolynomialToChart_F, map_zero]
  rw [literalOriginalAxisEquation_split K b, map_add, map_pow, map_mul] at h0
  exact h0

/-- The exact maximal ideal in the original named chart local ring at its
actual marked point is generated by the original transverse ratio t. -/
theorem literalOriginalAxisLocal_maximal_transverse :
    IsLocalRing.maximalIdeal (LiteralOriginalAxisLocal K b) =
      Ideal.span ({literalOriginalAxisLocalWrite K b (MvPolynomial.X (1 : Fin 2))} :
        Set (LiteralOriginalAxisLocal K b)) := by
  let L := LiteralOriginalAxisLocal K b
  let w := literalOriginalAxisLocalWrite K b
  let s : L := w (MvPolynomial.X (0 : Fin 2))
  let t : L := w (MvPolynomial.X (1 : Fin 2))
  let u : L := w (literalOriginalAxisSlopeFactor K b)
  let k := literalOriginalAxisContactPred b + 1
  let I : Ideal L := Ideal.span ({t} : Set L)
  have ht : t ∈ I := Ideal.subset_span (Set.mem_singleton _)
  have hpow : t^k ∈ I := by
    change t^(literalOriginalAxisContactPred b + 1) ∈ I
    rw [pow_succ]
    exact I.mul_mem_left _ ht
  have hrel : t^k + s*u = 0 := literalOriginalAxisLocal_relation K b
  have hs : s ∈ I := by
    have hx : s*u = -(t^k) := by
      calc
        s*u = (t^k + s*u) - t^k := by ring
        _ = -(t^k) := by rw [hrel, zero_sub]
    have hsu : u*s ∈ I := by
      rw [mul_comm u s, hx]
      exact neg_mem hpow
    exact (I.unit_mul_mem_iff_mem (literalOriginalAxisLocal_slope_unit K b)).mp hsu
  have hm := literalOriginalAxisLocal_maximal_all_coordinates K b
  change IsLocalRing.maximalIdeal L = I
  rw [hm]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    rcases ((show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) j) with rfl | rfl
    · exact hs
    · exact ht
  · apply Ideal.span_le.mpr
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact Ideal.subset_span ⟨(1 : Fin 2), rfl⟩

end EPIPaperISexticProj
