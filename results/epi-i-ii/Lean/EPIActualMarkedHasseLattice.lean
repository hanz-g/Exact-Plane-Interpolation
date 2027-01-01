import EPI.JetRank
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The original D+1 Hasse matrix over the marked base ring, its exact
field readback, and its saturated kernel. No DVR family is asserted here. -/
open EPIShared.ActualAtSitesMatrix

namespace EPIPaperI.OriginalMarkedHasseLattice

universe u v w
variable {ι : Type u}
noncomputable section

def arcMarkedValue {R : Type v} (p : ι → R × R) (i : ι × Bool) : R :=
  if i.2 then (p i.1).1 else (p i.1).2

def arcMarkedSpecialization {R : Type v} [CommRing R] (p : ι → R × R) :
    MvPolynomial (ι × Bool) ℤ →+* R :=
  (MvPolynomial.eval (arcMarkedValue p)).comp (MvPolynomial.map (Int.castRingHom R))

def mapArcMarks {R : Type v} [CommRing R] {S : Type w} [CommRing S]
    (f : R →+* S) (p : ι → R × R) : ι → S × S :=
  fun i => (f (p i).1, f (p i).2)

theorem arcMarkedSpecialization_map {R : Type v} [CommRing R] {S : Type w} [CommRing S]
    (f : R →+* S) (p : ι → R × R) :
    arcMarkedSpecialization (mapArcMarks f p) = f.comp (arcMarkedSpecialization p) := by
  ext i
  · simp [arcMarkedSpecialization]
  · rcases i with ⟨i, b⟩
    cases b <;> simp [arcMarkedSpecialization, arcMarkedValue, mapArcMarks]

def arcHasseMatrix {R : Type v} [CommRing R] (n : ι → ℕ) (p : ι → R × R) (D : ℕ) :
    Matrix (Row n) (Column (D + 1)) R :=
  (universalMatrix ℤ n (D + 1)).map (arcMarkedSpecialization p)

def arcHasseLinear {R : Type v} [CommRing R] (n : ι → ℕ) (p : ι → R × R) (D : ℕ) :
    (Column (D + 1) → R) →ₗ[R] (Row n → R) :=
  (arcHasseMatrix n p D).mulVecLin

abbrev OriginalHasseLattice {R : Type v} [CommRing R] (n : ι → ℕ)
    (p : ι → R × R) (D : ℕ) :=
  (arcHasseLinear n p D).ker

theorem arcHasseMatrix_map {R : Type v} [CommRing R] {S : Type w} [CommRing S]
    (f : R →+* S) (n : ι → ℕ) (p : ι → R × R) (D : ℕ) :
    (arcHasseMatrix n p D).map f = arcHasseMatrix n (mapArcMarks f p) D := by
  ext i j
  change f (arcMarkedSpecialization p ((universalMatrix ℤ n (D + 1)) i j)) =
    arcMarkedSpecialization (mapArcMarks f p) ((universalMatrix ℤ n (D + 1)) i j)
  exact (congrArg (fun g : MvPolynomial (ι × Bool) ℤ →+* S =>
    g ((universalMatrix ℤ n (D + 1)) i j)) (arcMarkedSpecialization_map f p)).symm

theorem arcHasseLinear_field {F : Type w} [Field F]
    (n : ι → ℕ) (p : ι → F × F) (D : ℕ) :
    arcHasseLinear n p D =
      (packTarget F n).toLinearMap.comp
        ((BiranII.atSites n p (D + 1)).comp (packSource F (D + 1)).symm.toLinearMap) :=
  specialize_mulVecLin n p (D + 1)

theorem arcHasseLinear_map_to_field {R : Type v} [CommRing R] {F : Type w} [Field F]
    (f : R →+* F) (n : ι → ℕ) (p : ι → R × R) (D : ℕ) :
    ((arcHasseMatrix n p D).map f).mulVecLin =
      (packTarget F n).toLinearMap.comp
        ((BiranII.atSites n (fun i => (f (p i).1, f (p i).2)) (D + 1)).comp
          (packSource F (D + 1)).symm.toLinearMap) :=
  (congrArg (fun M : Matrix (Row n) (Column (D + 1)) F => M.mulVecLin)
    (arcHasseMatrix_map f n p D)).trans (arcHasseLinear_field n (mapArcMarks f p) D)

section Reduction

variable {R : Type v} [CommRing R] [IsDomain R]
variable (n : ι → ℕ) (p : ι → R × R) (D : ℕ)

theorem original_hasse_lattice_saturated (t : R) (ht : t ≠ 0) (c : Column (D + 1) → R) :
    t • c ∈ OriginalHasseLattice n p D ↔ c ∈ OriginalHasseLattice n p D := by
  simp only [LinearMap.mem_ker, map_smul]
  constructor
  · intro h
    funext r
    have hr := congrFun h r
    change t * (arcHasseLinear n p D c) r = 0 at hr
    exact (mul_eq_zero.mp hr).resolve_left ht
  · intro h
    rw [h, smul_zero]

/-- Literal same residues, not merely equality of dimensions. Thus
L/tL injects into the ambient reduction even when the special fibre
has more vanishing jet coefficients than the extending lattice. -/
theorem original_hasse_lattice_mod_uniformizer
    (t : R) (ht : t ≠ 0) (x y : OriginalHasseLattice n p D) :
    (∀ j : Column (D + 1),
      Ideal.Quotient.mk (Ideal.span ({t} : Set R)) (x.val j) =
        Ideal.Quotient.mk (Ideal.span ({t} : Set R)) (y.val j)) ↔
    ∃ z : OriginalHasseLattice n p D, x - y = t • z := by
  constructor
  · intro h
    have hd (j : Column (D + 1)) : ∃ z : R, x.val j - y.val j = t * z := by
      have hzero : Ideal.Quotient.mk (Ideal.span ({t} : Set R)) (x.val j - y.val j) = 0 := by
        rw [map_sub, h j, sub_self]
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
    let z : Column (D + 1) → R := fun j => Classical.choose (hd j)
    have hz : t • z = x.val - y.val := by
      funext j
      exact (Classical.choose_spec (hd j)).symm
    have hzMem : z ∈ OriginalHasseLattice n p D :=
      (original_hasse_lattice_saturated n p D t ht z).mp
        (Eq.mp (congrArg (fun c : Column (D + 1) → R => c ∈ OriginalHasseLattice n p D) hz.symm)
          ((OriginalHasseLattice n p D).sub_mem x.property y.property))
    exact ⟨⟨z, hzMem⟩, Subtype.ext hz.symm⟩
  · rintro ⟨z, hz⟩ j
    have hl := congrArg (fun w : OriginalHasseLattice n p D => w.val j) hz
    change x.val j - y.val j = t * z.val j at hl
    have ht0 : Ideal.Quotient.mk (Ideal.span ({t} : Set R)) t = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self t)
    apply sub_eq_zero.mp
    rw [← map_sub, hl, map_mul, ht0, zero_mul]

end Reduction
end
end EPIPaperI.OriginalMarkedHasseLattice
