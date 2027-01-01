import EPIPaperISexticOriginalCobleDVRMarkedArc

/-! The original Coble DVR marks are actual section graphs on the
relative affine plane. Their common centre uses their exact evaluation
kernels and the fibre arrow reads the actual old projective marks. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIOneMarkedRees AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

def originalCobleDVRGraphEval (v : Fin 10 → K × K) (i : Fin 10) :
    MvPolynomial (Fin 2) (PowerSeries K) →+* PowerSeries K :=
  MvPolynomial.eval (markCoordinate (originalCobleDVRMarkedArc K v i))

theorem originalCobleDVRGraphEval_ker (v : Fin 10 → K × K) (i : Fin 10) :
    RingHom.ker (originalCobleDVRGraphEval K v i) = mark (originalCobleDVRMarkedArc K v) i := by
  let R := PowerSeries K
  let S := MvPolynomial (Fin 2) R
  let p := originalCobleDVRMarkedArc K v
  let I : Ideal S := mark p i
  let c : Fin 2 → R := markCoordinate (p i)
  let e : S →+* R := originalCobleDVRGraphEval K v i
  let q : S →+* S ⧸ I := Ideal.Quotient.mk I
  have hX (j : Fin 2) : q (MvPolynomial.X j) = q (MvPolynomial.C (c j)) := by
    have hj : (MvPolynomial.X j : S) - MvPolynomial.C (c j) ∈ I := axis_mem_mark p i j
    have hz : q ((MvPolynomial.X j : S) - MvPolynomial.C (c j)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hj
    exact sub_eq_zero.mp ((map_sub q _ _).symm.trans hz)
  have hq : q = (q.comp MvPolynomial.C).comp e := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change q (MvPolynomial.C a) = q (MvPolynomial.C (MvPolynomial.eval c (MvPolynomial.C a)))
      rw [MvPolynomial.eval_C]
    · intro j
      change q (MvPolynomial.X j) = q
        (MvPolynomial.C (MvPolynomial.eval c (MvPolynomial.X j)))
      rw [MvPolynomial.eval_X]
      exact hX j
  change e.ker = I
  apply le_antisymm
  · intro F hF
    have hF₀ : e F = 0 := RingHom.mem_ker.mp hF
    have hqF := RingHom.congr_fun hq F
    change q F = q (MvPolynomial.C (e F)) at hqF
    rw [hF₀,map_zero,map_zero] at hqF
    exact Ideal.Quotient.eq_zero_iff_mem.mp hqF
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply RingHom.mem_ker.mpr
    change MvPolynomial.eval c (MvPolynomial.X j - MvPolynomial.C (c j)) = 0
    rw [map_sub, MvPolynomial.eval_X,MvPolynomial.eval_C,sub_self]

def originalCobleDVRMarkGraph (v : Fin 10 → K × K) (i : Fin 10) :
    Spec (CommRingCat.of (PowerSeries K)) ⟶
      Spec (CommRingCat.of (MvPolynomial (Fin 2) (PowerSeries K))) :=
  Spec.map (CommRingCat.ofHom (originalCobleDVRGraphEval K v i))

theorem originalCobleDVRMarkGraph_is_section (v : Fin 10 → K × K) (i : Fin 10) :
    originalCobleDVRMarkGraph K v i ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.C :
        PowerSeries K →+* MvPolynomial (Fin 2) (PowerSeries K))) = 𝟙 _ := by
  let e := originalCobleDVRGraphEval K v i
  let C : PowerSeries K →+* MvPolynomial (Fin 2) (PowerSeries K) := MvPolynomial.C
  have h : e.comp C = RingHom.id (PowerSeries K) := by
    apply RingHom.ext
    intro c
    exact MvPolynomial.eval_C c
  change Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom C) = 𝟙 _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h, CommRingCat.ofHom_id, Spec.map_id]

private theorem originalCobleDVRGraphEval_residue (v : Fin 10 → K × K) (i : Fin 10) :
    (PowerSeries.constantCoeff (R := K)).comp (originalCobleDVRGraphEval K v i) =
      (pointEval (originalCobleOldRosterA K i) (originalCobleOldRosterB K i)).toRingHom.comp
        (MvPolynomial.map (PowerSeries.constantCoeff (R := K))) := by
  let a := originalCobleOldRosterA K i
  let b := originalCobleOldRosterB K i
  let p := originalCobleDVRMarkedArc K v i
  let δ := PowerSeries.constantCoeff (R := K)
  let e := pointEval a b
  apply MvPolynomial.ringHom_ext
  · intro c
    change δ (MvPolynomial.eval (markCoordinate p) (MvPolynomial.C c)) =
      e (MvPolynomial.map δ (MvPolynomial.C c))
    rw [MvPolynomial.eval_C,MvPolynomial.map_C]
    exact (e.commutes (δ c)).symm
  · intro j
    have hc : (δ p.1, δ p.2) = (a,b) :=
      congrFun (originalCobleDVRMarkedArc_central K v) i
    change δ (MvPolynomial.eval (markCoordinate p) (MvPolynomial.X j)) =
      e (MvPolynomial.map δ (MvPolynomial.X j))
    rw [MvPolynomial.eval_X,MvPolynomial.map_X]
    have he : e (MvPolynomial.X j) = if j = 0 then a else b :=
      MvPolynomial.aeval_X (R := K) (fun n : Fin 2 => if n = 0 then a else b) j
    rw [he]
    refine Fin.cases ?_ (fun k => ?_) j
    · exact (congrArg Prod.fst hc).trans (ite_eq_left rfl).symm
    · exact (congrArg Prod.snd hc).trans (ite_eq_right (Fin.succ_ne_zero k)).symm

theorem originalCobleDVRGraphEval_surjective (v : Fin 10 → K × K) (i : Fin 10) :
    Function.Surjective (originalCobleDVRGraphEval K v i) :=
  fun a => ⟨MvPolynomial.C a, MvPolynomial.eval_C a⟩

theorem originalCobleDVRMarkGraph_specialization_square
    (v : Fin 10 → K × K) (i : Fin 10) :
    Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := K))) ≫
      originalCobleDVRMarkGraph K v i =
    affineSpecAt (originalCobleOldRosterA K i) (originalCobleOldRosterB K i) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (PowerSeries.constantCoeff (R := K)))) := by
  let d := CommRingCat.ofHom (PowerSeries.constantCoeff (R := K))
  let e := CommRingCat.ofHom (originalCobleDVRGraphEval K v i)
  let b := CommRingCat.ofHom
    (pointEval (originalCobleOldRosterA K i) (originalCobleOldRosterB K i)).toRingHom
  let c : CommRingCat.of (MvPolynomial (Fin 2) (PowerSeries K)) ⟶ CommRingCat.of (Poly₂ K) :=
    CommRingCat.ofHom (MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K)))
  have h : e ≫ d = c ≫ b := CommRingCat.hom_ext (originalCobleDVRGraphEval_residue K v i)
  change Spec.map d ≫ Spec.map e = Spec.map b ≫ Spec.map c
  exact (Spec.map_comp e d).symm.trans
    ((congrArg Spec.map h).trans (Spec.map_comp c b))

theorem originalCobleDVRMarkGraph_central_plane_read
    (i : Fin 10) :
    affineSpecAt (originalCobleOldRosterA K i) (originalCobleOldRosterB K i) ≫ parameterization K =
      originalY0MarkedFieldPoint K (originalCobleFinTenOrder i) ≫
        literalSexticOriginalQuotientToPlane K :=
  (originalCobleMarkedFieldPoint_old_plane K (originalCobleFinTenOrder i)).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
