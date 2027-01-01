import PaperIFiveSextic
import PaperISexticSameLift

/-! Provenance-preserving transport from the authentic §13.6 five-character
roster at 1021 to the original affine image. No assertion that the lift
data currently have a verified characteristic-zero witness after reset. -/
noncomputable section

namespace EPIPaperISexticProj
abbrev ActualE0PairIndex := Fin 2 × Fin 5
abbrev ActualE0BranchIndex := Bool × ActualE0PairIndex

/-- Two true reciprocal-quartic seeds and five actual fifth-root lifts, in
their original order. Residue is only on R, never on the field K. -/
structure ActualE0FiveLiftRoster (R : Type*) [CommRing R] (red : R →+* PaperIFiveSextic.F) where
  seed : Fin 2 → R
  quotient : Fin 2 → R
  rotation : Fin 5 → R
  seed_relation : ∀ i, (seed i)^5 * PaperISexticLift.U (quotient i) = 1
  quotient_quartic : ∀ i, PaperISexticLift.quartic (quotient i) = 0
  rotation_fifth : ∀ j, (rotation j)^5 = 1
  seed_residue : ∀ i, red (seed i) = PaperIFiveSextic.baseA i
  mate_residue : ∀ i, red (quotient i * seed i) = PaperIFiveSextic.baseB i
  rotation_residue : ∀ j, red (rotation j) = PaperIFiveSextic.rho j

namespace ActualE0FiveLiftRoster

variable {R : Type*} [CommRing R] {red : R →+* PaperIFiveSextic.F}
variable (d : ActualE0FiveLiftRoster R red)

def left (i : ActualE0PairIndex) : R := d.rotation i.2 * d.seed i.1
def right (i : ActualE0PairIndex) : R := d.quotient i.1 * d.left i

/-- The actual side/seed/rotation index order, false=left. -/
def branch (t : ActualE0BranchIndex) : R := if t.1 then d.right t.2 else d.left t.2

theorem left_residue (i : ActualE0PairIndex) :
    red (d.left i) = PaperIFiveSextic.left i := by
  unfold left PaperIFiveSextic.left
  rw [map_mul, d.rotation_residue, d.seed_residue]

theorem right_residue (i : ActualE0PairIndex) :
    red (d.right i) = PaperIFiveSextic.right i := by
  change red (d.quotient i.1 * (d.rotation i.2 * d.seed i.1)) =
    PaperIFiveSextic.rho i.2 * PaperIFiveSextic.baseB i.1
  rw [mul_left_comm (d.quotient i.1), map_mul, d.rotation_residue, d.mate_residue]

theorem branch_residue (t : ActualE0BranchIndex) :
    red (d.branch t) = PaperIFiveSextic.root t := by
  rcases t with ⟨s,i⟩
  cases s
  · change red (d.left i) = PaperIFiveSextic.left i
    exact d.left_residue i
  · change red (d.right i) = PaperIFiveSextic.right i
    exact d.right_residue i

variable {K : Type*} [Field K] (inc : R →+* K)

theorem branch_nonzero (hinj : Function.Injective inc) (t : ActualE0BranchIndex) : inc (d.branch t) ≠ 0 := by
  intro h
  have hR : d.branch t = 0 := hinj (h.trans (map_zero inc).symm)
  have hF : PaperIFiveSextic.root t = 0 :=
    (d.branch_residue t).symm.trans ((congrArg red hR).trans (map_zero red))
  exact PaperIFiveSextic.nonzero20 t hF

/-- All twenty original normalization parameters have different squares,
transported through the true residual roster; this is not fiber exhaustion. -/
theorem branch_square_injective (hinj : Function.Injective inc) :
    Function.Injective (fun t : ActualE0BranchIndex => (inc (d.branch t))^2) := by
  intro s t h
  have hR : (d.branch s)^2 = (d.branch t)^2 := hinj
    ((map_pow inc (d.branch s) 2).trans (h.trans (map_pow inc (d.branch t) 2).symm))
  have hF := congrArg red hR
  rw [map_pow, map_pow, d.branch_residue, d.branch_residue] at hF
  exact PaperIFiveSextic.square20_distinct hF

theorem left_unit (hinj : Function.Injective inc) (i : ActualE0PairIndex) : IsUnit (inc (d.left i)) :=
  isUnit_iff_ne_zero.mpr (d.branch_nonzero inc hinj (false,i))

theorem right_unit (hinj : Function.Injective inc) (i : ActualE0PairIndex) : IsUnit (inc (d.right i)) :=
  isUnit_iff_ne_zero.mpr (d.branch_nonzero inc hinj (true,i))

theorem left_E0 (i : ActualE0PairIndex) :
    (inc (d.left i))^5 * PaperISexticLift.U (inc (d.quotient i.1)) = 1 := by
  have hR : (d.left i)^5 * PaperISexticLift.U (d.quotient i.1) = 1 := by
    unfold left
    rw [mul_pow, d.rotation_fifth, one_mul, d.seed_relation]
  have hK := congrArg inc hR
  simpa only [PaperISexticLift.U, map_mul, map_pow, map_add, map_one] using hK

theorem quotient_E0 (i : ActualE0PairIndex) :
    PaperISexticLift.quartic (inc (d.quotient i.1)) = 0 := by
  have hK := congrArg inc (d.quotient_quartic i.1)
  simpa only [PaperISexticLift.quartic, map_pow, map_mul, map_sub, map_add, map_ofNat,
    map_one, map_zero] using hK

theorem right_parameter (i : ActualE0PairIndex) :
    inc (d.right i) = inc (d.quotient i.1) * inc (d.left i) :=
  map_mul inc _ _

/-- Unit proof in the reciprocal-ratio form, kept before any scheme
or divided-power derivative expression is elaborated. -/
theorem ratio_right_unit (hinj : Function.Injective inc) (i : ActualE0PairIndex) :
    IsUnit (inc (d.quotient i.1) * inc (d.left i)) :=
  (d.right_parameter inc i) ▸ d.right_unit inc hinj i

end ActualE0FiveLiftRoster
end EPIPaperISexticProj
