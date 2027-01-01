import EPIPaperISymbolCoefficientRows

/-! Approximate plane sections with the Hasse equations imposed through
order w. Their residues contain all extending sections. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals

def approxSpace (D : Div) (b : Ten → PowerSeries K × PowerSeries K) (w : ℕ) :
    Submodule (PowerSeries K) (CoeffCol D → PowerSeries K) where
  carrier := {z | ∀ i, PowerSeries.X ^ (w+1) ∣ jetRows D b z i}
  zero_mem' i := by simp
  add_mem' {u v} f g i := by
    rw [map_add,Pi.add_apply]
    exact dvd_add (f i) (g i)
  smul_mem' a v f i := by
    rw [map_smul,Pi.smul_apply,smul_eq_mul]
    exact dvd_mul_of_dvd_right (f i) _

theorem approx_mono {w' : ℕ} (l : w' ≤ w) :
    approxSpace D b w ≤ approxSpace D b w' :=
  fun _ h i => (pow_dvd_pow _ (Nat.succ_le_succ l)).trans (h i)

theorem approx_cancel (z : CoeffCol D → PowerSeries K) :
    (PowerSeries.X : PowerSeries K) • z ∈ approxSpace D b (w+1) ↔
      z ∈ approxSpace D b w := by
  change (∀ i, PowerSeries.X^(w+1+1) ∣ jetRows D b (PowerSeries.X • z) i) ↔
    ∀ i, PowerSeries.X^(w+1) ∣ jetRows D b z i
  rw [map_smul, pow_succ']
  simp only [Pi.smul_apply,smul_eq_mul,mul_dvd_mul_iff_left (PowerSeries.X_ne_zero (R := K))]

def jetSpace (D : Div) (b : Ten → PowerSeries K × PowerSeries K) (w : ℕ) :
    Submodule K (Rows K D w) :=
  ((approxSpace D b w).restrictScalars K).map (packRows K D w)

def residueRows (K : Type*) [Field K] (D : Div) (w : ℕ) : Rows K D w →ₗ[K] R K :=
  (polynomialForm D K).comp (LinearMap.pi fun i =>
    (LinearMap.proj (R := K) (φ := fun _ : Fin (w+1) => K) 0).comp (LinearMap.proj i))

theorem read_residue (z : CoeffCol D → PowerSeries K) (w : ℕ) :
    residueRows K D w (packRows K D w z) = fibre K (planeColumn K D z) := by
  change Seam.unpack (fun i => PowerSeries.coeff 0 (z i)) =
    MvPolynomial.map constantCoeff (Seam.unpack z)
  rw [Seam.unpack_map]
  congr 1
  funext i
  exact PowerSeries.coeff_zero_eq_constantCoeff_apply _

def residues (D : Div) (b : Ten → PowerSeries K × PowerSeries K) (w : ℕ) :
    Submodule K (R K) :=
  (jetSpace D b w).map (residueRows K D w)

instance residues_fd (D : Div) (b : Ten → PowerSeries K × PowerSeries K) (w : ℕ) :
    FiniteDimensional K (residues D b w) := by unfold residues; infer_instance

theorem mem_residues (f : R K) :
    f ∈ residues D b w ↔
    ∃ z ∈ approxSpace D b w, fibre K (planeColumn K D z) = f := by
  constructor
  · rintro ⟨_,⟨z,h,rfl⟩,rfl⟩
    exact ⟨z,h,(read_residue z w).symm⟩
  · rintro ⟨z,h,rfl⟩
    exact ⟨_,⟨z,h,rfl⟩,read_residue z w⟩

theorem extending_le_residues (D : Div) (b : Ten → PowerSeries K × PowerSeries K) (w : ℕ) :
    extending D b ≤ residues D b w := by
  intro f h
  obtain ⟨z,hz,rfl⟩ := (extending_iff _).mp h
  apply (mem_residues _).mpr
  refine ⟨z,?_,rfl⟩
  intro i
  change PowerSeries.X^(w+1) ∣ Smoothing.tests D b (Seam.unpack z) i
  rw [hz]
  exact dvd_zero _

theorem constant_test {z : CoeffCol D → PowerSeries K} (hz : z ∈ approxSpace D b w) :
    jetRows D (reduceMarks constantCoeff b) (constantCoeff ∘ z) = 0 := by
  rw [← jetRows_map]
  funext i
  change constantCoeff (jetRows D b z i) = 0
  have l : PowerSeries.X ^ (w+1) ∣ jetRows D b z i := hz i
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact PowerSeries.X_pow_dvd_iff.mp l 0 (Nat.zero_lt_succ w)

theorem unpack_section {z : CoeffCol D → K} (h : jetRows D v z = 0) :
    Seam.unpack z ∈ sections v D := by
  apply mem_sections.mpr
  refine ⟨?_,tests_iff.mp ?_⟩
  · rcases Seam.unpack_bound z with e|e
    · simp [e]
    exact Nat.le_of_lt_succ e
  · exact h

theorem central_value (z : CoeffCol D → PowerSeries K) :
    fibre K (planeColumn K D z) = Seam.unpack (constantCoeff ∘ z) := by
  rw [← read_residue z 0]
  change Seam.unpack (fun i => PowerSeries.coeff 0 (z i)) = Seam.unpack (constantCoeff ∘ z)
  congr 1
  funext i
  exact PowerSeries.coeff_zero_eq_constantCoeff_apply _

theorem residues_le_sections (D : Div) (b : Ten → PowerSeries K × PowerSeries K) (w : ℕ) :
    residues D b w ≤ sections (reduceMarks constantCoeff b) D := by
  intro f h
  obtain ⟨z,hz,e⟩ := (mem_residues _).mp h
  rw [← e,central_value]
  exact unpack_section (constant_test hz)

theorem residues_mono {w' : ℕ} (h : w' ≤ w) : residues D b w ≤ residues D b w' := by
  intro f hf
  obtain ⟨z,hz,e⟩ := (mem_residues _).mp hf
  exact (mem_residues _).mpr ⟨z, approx_mono h hz,e⟩

theorem lower_approx (D : Div) (b : Ten → PowerSeries K × PowerSeries K) (w : ℕ) :
    genericDim (ordersOf D) (D.1.toNat+1) ≤ finrank K (residues D b w) :=
  (extending_lower D b).trans (Submodule.finrank_mono (extending_le_residues D b w))

end
end EPI.Incidence.Coble.TwoWeights
