import EPIPaperISexticProjectiveCover
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

/-! True A-chart source/target rings, and the affine-chart morphism with coordinates
B/A and C/A. This definition alone does not glue the B and C charts. -/
noncomputable section
open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev planeGrade (S : Type*) [CommRing S] := MvPolynomial.homogeneousSubmodule (Fin 3) S
abbrev SrcA (S : Type*) [CommRing S] := Away (grade S) (formA S)

def planeY (S : Type*) [CommRing S] (j : Fin 3) : MvPolynomial (Fin 3) S := MvPolynomial.X j
abbrev Tgt0 (S : Type*) [CommRing S] := Away (planeGrade S) (planeY S 0)

def ratioBA (S : Type*) [CommRing S] : SrcA S :=
  Away.mk (grade S) (formA_grade S) 1 (formB S) (by simpa only [one_smul] using formB_grade S)

def ratioCA (S : Type*) [CommRing S] : SrcA S :=
  Away.mk (grade S) (formA_grade S) 1 (formC S) (by simpa only [one_smul] using formC_grade S)

theorem planeY_grade (S : Type*) [CommRing S] (j : Fin 3) :
    planeY S j ∈ planeGrade S 1 :=
  MvPolynomial.isHomogeneous_X S j

def planeRatio (S : Type*) [CommRing S] (j : Fin 3) : Tgt0 S :=
  Away.mk (planeGrade S) (planeY_grade S 0) 1 (planeY S j)
    (by simpa only [one_smul] using planeY_grade S j)

theorem away_ratio_mul {Q D : Type*} [CommRing Q] [CommRing D]
    {σ : Type*} [SetLike σ Q] [AddSubgroupClass σ Q] (G : ℕ → σ) [GradedRing G]
    (e : Q →+* D) {p a : Q} (hp : IsUnit (e p)) {d : ℕ} (hpd : p ∈ G d)
    (ha : a ∈ G (1 • d)) :
    Away.lift G e hp (Away.mk G hpd 1 a ha) * e p = e a := by
  have hmul : (↑hp.unit⁻¹ : D) * e p = 1 := hp.val_inv_mul
  rw [Away.lift_mk, pow_one, mul_assoc, hmul, mul_one]

/-- Homogeneous coordinate substitution on the target Y₀-chart:
Y₀ ↦ 1, Y₁ ↦ B/A, Y₂ ↦ C/A. -/
def chartCoordinates (S : Type*) [CommRing S] (j : Fin 3) : SrcA S :=
  if j = 0 then 1 else if j = 1 then ratioBA S else ratioCA S

def chartPolynomial (S : Type*) [CommRing S] : MvPolynomial (Fin 3) S →+* SrcA S :=
  MvPolynomial.eval₂Hom (algebraMap S (SrcA S)) (chartCoordinates S)

@[simp] theorem chartPolynomial_Y (S : Type*) [CommRing S] (j : Fin 3) :
    chartPolynomial S (planeY S j) = chartCoordinates S j :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem targetDenom (S : Type*) [CommRing S] : IsUnit (chartPolynomial S (planeY S 0)) := by
  rw [chartPolynomial_Y]
  exact isUnit_one

def chartPullback (S : Type*) [CommRing S] : Tgt0 S →+* SrcA S :=
  Away.lift (planeGrade S) (chartPolynomial S) (targetDenom S)

theorem chartPullback_ratio (S : Type*) [CommRing S] (j : Fin 3) :
    chartPullback S (planeRatio S j) = chartCoordinates S j := by
  have h := away_ratio_mul (planeGrade S) (chartPolynomial S) (targetDenom S)
    (a := planeY S j) (planeY_grade S 0) (by simpa only [one_smul] using planeY_grade S j)
  have h0 : chartPolynomial S (planeY S 0) = 1 := by rw [chartPolynomial_Y]; rfl
  rw [h0, mul_one, chartPolynomial_Y] at h
  exact h

@[simp] theorem chartPullback_Y1 (S : Type*) [CommRing S] :
    chartPullback S (planeRatio S 1) = ratioBA S :=
  chartPullback_ratio S 1

@[simp] theorem chartPullback_Y2 (S : Type*) [CommRing S] :
    chartPullback S (planeRatio S 2) = ratioCA S :=
  chartPullback_ratio S 2

def chartSexticMap (S : Type*) [CommRing S] :
    Spec (CommRingCat.of (SrcA S)) ⟶ Proj (planeGrade S) :=
  Spec.map (CommRingCat.ofHom (chartPullback S)) ≫
    Proj.awayι (planeGrade S) (planeY S 0) (planeY_grade S 0) (by decide : 0 < (1 : ℕ))

/-- Normalized coordinates [t:1], valid for any coefficient-ring homomorphism.
One must still supply a unit witness to enter the actual A-chart. -/
def paramCoords {D : Type*} [CommRing D] (t : D) (j : Fin 2) : D := if j = 0 then t else 1

def paramPolynomial {S D : Type*} [CommRing S] [CommRing D] (e : S →+* D) (t : D) :
    Poly S →+* D := MvPolynomial.eval₂Hom e (paramCoords t)

@[simp] theorem param_X {S D : Type*} [CommRing S] [CommRing D] (e : S →+* D) (t : D) :
    paramPolynomial e t (coordX S) = t :=
  MvPolynomial.eval₂Hom_X' _ _ _

@[simp] theorem param_Z {S D : Type*} [CommRing S] [CommRing D] (e : S →+* D) (t : D) :
    paramPolynomial e t (coordZ S) = 1 :=
  MvPolynomial.eval₂Hom_X' _ _ _

@[simp] theorem param_A {S D : Type*} [CommRing S] [CommRing D] (e : S →+* D) (t : D) :
    paramPolynomial e t (formA S) = t^2 := by
  simp only [formA, map_mul, map_pow, param_X, param_Z, one_pow, mul_one]

@[simp] theorem param_B {S D : Type*} [CommRing S] [CommRing D] (e : S →+* D) (t : D) :
    paramPolynomial e t (formB S) = t^6 + t := by
  simp only [formB, map_add, map_mul, map_pow, param_X, param_Z, one_pow, mul_one]

@[simp] theorem param_C {S D : Type*} [CommRing S] [CommRing D] (e : S →+* D) (t : D) :
    paramPolynomial e t (formC S) = 89*t^5 + 1 := by
  have hc : paramPolynomial e t (MvPolynomial.C (89 : S)) = 89 := by
    change MvPolynomial.eval₂Hom e (paramCoords t) (MvPolynomial.C (89 : S)) = _
    rw [MvPolynomial.eval₂Hom_C, map_ofNat]
  simp only [formC, map_add, map_mul, map_pow, param_X, param_Z, one_pow, mul_one, hc]

theorem unitA {S D : Type*} [CommRing S] [CommRing D] (e : S →+* D) {t : D}
    (ht : IsUnit t) : IsUnit (paramPolynomial e t (formA S)) :=
  (param_A e t).symm ▸ ht.pow 2

def paramAtA {S D : Type*} [CommRing S] [CommRing D] (e : S →+* D) {t : D}
    (ht : IsUnit t) : SrcA S →+* D :=
  Away.lift (grade S) (paramPolynomial e t) (unitA e ht)

theorem read_actual_BA {S D : Type*} [CommRing S] [CommRing D] (e : S →+* D)
    {t v : D} (htv : t*v = 1) (ht : IsUnit t) :
    paramAtA e ht (ratioBA S) = t^4 + v := by
  apply (ht.pow 2).mul_right_cancel
  have h := away_ratio_mul (grade S) (paramPolynomial e t) (unitA e ht)
    (a := formB S) (formA_grade S) (by simpa only [one_smul] using formB_grade S)
  change paramAtA e ht (ratioBA S) * paramPolynomial e t (formA S) =
    paramPolynomial e t (formB S) at h
  rw [param_A, param_B] at h
  calc
    _ = t^6+t := h
    _ = t^6+t*(t*v) := by rw [htv,mul_one]
    _ = (t^4+v)*t^2 := by ring

theorem read_actual_CA {S D : Type*} [CommRing S] [CommRing D] (e : S →+* D)
    {t v : D} (htv : t*v = 1) (ht : IsUnit t) :
    paramAtA e ht (ratioCA S) = 89*t^3+v^2 := by
  apply (ht.pow 2).mul_right_cancel
  have h := away_ratio_mul (grade S) (paramPolynomial e t) (unitA e ht)
    (a := formC S) (formA_grade S) (by simpa only [one_smul] using formC_grade S)
  change paramAtA e ht (ratioCA S) * paramPolynomial e t (formA S) =
    paramPolynomial e t (formC S) at h
  rw [param_A, param_C] at h
  calc
    _ = 89*t^5+1 := h
    _ = 89*t^5+(t*v)^2 := by rw [htv,one_pow]
    _ = (89*t^3+v^2)*t^2 := by ring

end EPIPaperISexticProj
