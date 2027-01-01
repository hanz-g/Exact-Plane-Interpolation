import EPIPaperISexticOriginalCobleDVRPlaneCut

/-! The same physical τ cuts the actual ambient projective plane on every
native standard chart. This is the ambient analogue, not a replacement,
of the already verified marked Rees specialization. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry HomogeneousLocalization
open EPIPaperI.ActualPlaneChartZero (grade Poly₃)
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
local notation "Dvr" => PowerSeries K
local notation "HomPoly" => MvPolynomial (Fin 3) Dvr
local notation "G" => originalCobleDVRPlaneGrading K
local notation "H" => EPIPaperI.ActualPlaneChartZero.grade K
local notation "F" => originalCobleDVRPlaneGradedCut K
local notation "ρ" => (PowerSeries.constantCoeff : Dvr →+* K)
local notation "τ" => (PowerSeries.X : Dvr)
local notation "τc" => (algebraMap Dvr HomPoly τ)

def originalCobleDVRPlaneAwayCoeff (s : HomPoly) : Dvr →+* Away G s :=
  @algebraMap Dvr (Away G s) _ _
    (HomogeneousLocalization.algebra (R := Dvr) (A := HomPoly) (ι := ℕ) G (Submonoid.powers s))

theorem originalCobleDVRPlaneGradedCut_kernel :
    RingHom.ker (F).toRingHom = Ideal.span (Set.singleton τc) := by
  apply Ideal.ext
  intro p
  rw [RingHom.mem_ker]
  change MvPolynomial.map (σ := Fin 3) ρ p = 0 ↔ p ∈ Ideal.span (Set.singleton τc)
  have hd : τc ∣ p ↔ MvPolynomial.map (σ := Fin 3) ρ p = 0 :=
    MvPolynomial.C_dvd_iff_map_hom_eq_zero ρ τ
      (fun x => (PowerSeries.X_dvd_iff (φ := x)).symm) p
  have hm : p ∈ Ideal.span (Set.singleton τc) ↔ τc ∣ p :=
    (Ideal.mem_span_singleton : p ∈ Ideal.span ({τc} : Set HomPoly) ↔ τc ∣ p)
  exact hd.symm.trans hm.symm

private theorem homogeneous_plane_tau_factor {a : HomPoly} {n : ℕ}
    (ha : a ∈ G n) (hz : F a = 0) : ∃ b ∈ G n, a = τc*b := by
  have hk : a ∈ RingHom.ker (F).toRingHom := RingHom.mem_ker.mpr hz
  rw [originalCobleDVRPlaneGradedCut_kernel K] at hk
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hk
  let bn := DirectSum.decompose G b n
  have ht : τc ∈ G 0 := SetLike.algebraMap_mem_graded G τ
  refine ⟨bn, bn.property, ?_⟩
  calc
    a = (DirectSum.decompose G a n : HomPoly) := (DirectSum.decompose_of_mem_same G ha).symm
    _ = (DirectSum.decompose G (τc*b) n : HomPoly) :=
      congrArg (fun x : HomPoly => (DirectSum.decompose G x n : HomPoly)) hb
    _ = τc*bn := DirectSum.coe_decompose_mul_of_left_mem_zero G ht

private theorem originalCobleDVRPlaneAway_tau_zero {s : HomPoly} {d : ℕ} (hs : s ∈ G d) :
    Away.map F s (originalCobleDVRPlaneAwayCoeff K s τ) = 0 := by
  let _ : Algebra Dvr (Away G s) :=
    HomogeneousLocalization.algebra (R := Dvr) (A := HomPoly) (ι := ℕ) G (Submonoid.powers s)
  have ht : τc ∈ RingHom.ker (F).toRingHom := by
    rw [originalCobleDVRPlaneGradedCut_kernel K]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hz : F (algebraMap Dvr HomPoly τ) = 0 := RingHom.mem_ker.mp ht
  change Away.map F s (algebraMap Dvr (Away G s) τ) = 0
  rw [← Away.mk_zero_eq_algebraMap hs τ, Away.map_mk]
  apply val_injective (Submonoid.powers (F s))
  rw [Away.val_mk, val_zero, Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff]
  exact ⟨1, by rw [hz,mul_zero]⟩

theorem originalCobleDVRPlaneAwayCut_kernel {s : HomPoly} {d : ℕ} (hs : s ∈ G d) :
    RingHom.ker (Away.map F s) =
      Ideal.span (Set.singleton (originalCobleDVRPlaneAwayCoeff K s τ)) := by
  let _ : Algebra Dvr (Away G s) :=
    HomogeneousLocalization.algebra (R := Dvr) (A := HomPoly) (ι := ℕ) G (Submonoid.powers s)
  apply le_antisymm
  · intro x hx
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective G hs x
    have hz0 : Away.map F s (Away.mk G hs n a ha) = 0 := RingHom.mem_ker.mp hx
    rw [Away.map_mk] at hz0
    have hz := congrArg (fun w : Away H (F s) => w.val) hz0
    rw [Away.val_mk, val_zero, Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at hz
    obtain ⟨⟨_, b, rfl⟩, hb⟩ := hz
    have hd : F (a*s^b) = 0 := by
      rw [map_mul, map_pow, mul_comm]
      exact hb
    have hgrade : a*s^b ∈ G ((n+b) • d) := by
      rw [add_nsmul]
      exact SetLike.mul_mem_graded ha (SetLike.pow_mem_graded b hs)
    obtain ⟨c,hc,he⟩ := homogeneous_plane_tau_factor K hgrade hd
    let aa : G ((n+b) • d) := ⟨a*s^b, hgrade⟩
    let cc : G ((n+b) • d) := ⟨c,hc⟩
    let mk : G ((n+b) • d) →ₗ[Dvr] Away G s := Away.mkLinearMap hs (n+b)
    have hscalar : aa = τ • cc := by
      apply Subtype.ext
      change a*s^b = τ • c
      exact he.trans (Algebra.smul_def τ c).symm
    have hprod : Away.mk G hs (n+b) (a*s^b) hgrade =
        originalCobleDVRPlaneAwayCoeff K s τ * Away.mk G hs (n+b) c hc := by
      calc
        _ = mk aa := (Away.mkLinearMap_apply hs (n+b) aa).symm
        _ = mk (τ • cc) := congrArg (fun z => mk z) hscalar
        _ = τ • mk cc := map_smul mk τ cc
        _ = _ := (Algebra.smul_def τ (mk cc)).trans
          (congrArg (fun y : Away G s => originalCobleDVRPlaneAwayCoeff K s τ*y)
            (Away.mkLinearMap_apply hs (n+b) cc))
    exact Ideal.mem_span_singleton.mpr
      ⟨Away.mk G hs (n+b) c hc, (Away.mk_mul_pow_cancel hs n b ha hgrade).symm.trans hprod⟩
  · intro x hx
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hx
    apply RingHom.mem_ker.mpr
    rw [map_mul, originalCobleDVRPlaneAway_tau_zero K hs]
    exact zero_mul ((Away.map F s b) : Away H (F s))

end EPIPaperISexticProj.E0AlgebraicSpecialization
