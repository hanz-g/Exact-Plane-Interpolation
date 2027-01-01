import EPIPaperISexticActualE0FiveLiftRosterCore

/-! Descent of the literal §13.6 roster through one common characteristic-zero
prime, once the actual flat integral model and its ordered residue reads
are supplied. This is not a construction of that monic tower. -/
noncomputable section

namespace EPIPaperISexticProj.ActualE0FiveLiftRoster

variable {R S : Type*} [CommRing R] [CommRing S]
  {red : R →+* PaperIFiveSextic.F}
  (d : ActualE0FiveLiftRoster R red)

/-- Exact transport of the same ordered seeds, ratios and rotations along a
commuting square with the original residue map. -/
def mapUnderResidue (f : R →+* S) (redS : S →+* PaperIFiveSextic.F)
    (h : redS.comp f = red) : ActualE0FiveLiftRoster S redS where
  seed i := f (d.seed i)
  quotient i := f (d.quotient i)
  rotation j := f (d.rotation j)
  seed_relation i := by
    have hi := congrArg f (d.seed_relation i)
    simpa only [PaperISexticLift.U, map_mul, map_pow, map_add, map_one] using hi
  quotient_quartic i := by
    have hi := congrArg f (d.quotient_quartic i)
    simpa only [PaperISexticLift.quartic, map_pow, map_mul, map_sub, map_add, map_ofNat,
      map_one, map_zero] using hi
  rotation_fifth j := by
    have hj := congrArg f (d.rotation_fifth j)
    simpa only [map_pow, map_one] using hj
  seed_residue i :=
    (RingHom.congr_fun h (d.seed i)).trans (d.seed_residue i)
  mate_residue i := by
    rw [← map_mul]
    exact (RingHom.congr_fun h (d.quotient i*d.seed i)).trans (d.mate_residue i)
  rotation_residue j :=
    (RingHom.congr_fun h (d.rotation j)).trans (d.rotation_residue j)

/-- The actual original residue ring map descends only on the quotient,
never on a fraction field. -/
def actualQuotientResidue (P : Ideal R) (hPE : P ≤ RingHom.ker red) :
    (R ⧸ P) →+* PaperIFiveSextic.F :=
  Ideal.Quotient.lift P red (fun _ hx => RingHom.mem_ker.mp (hPE hx))

theorem actualQuotientResidue_comp (P : Ideal R) (hPE : P ≤ RingHom.ker red) :
    (actualQuotientResidue P hPE).comp (Ideal.Quotient.mk P) = red :=
  Ideal.Quotient.lift_comp_mk P red (fun _ hx => RingHom.mem_ker.mp (hPE hx))

def actualQuotientRoster (P : Ideal R) (hPE : P ≤ RingHom.ker red) :
    ActualE0FiveLiftRoster (R ⧸ P) (actualQuotientResidue P hPE) :=
  d.mapUnderResidue (Ideal.Quotient.mk P) (actualQuotientResidue P hPE)
    (actualQuotientResidue_comp P hPE)

/-- The original pairing remains literal on the same quotient, in particular
the right branch is the original ordered ratio times the rotated seed. -/
theorem actualQuotientRoster_branches (P : Ideal R) (hPE : P ≤ RingHom.ker red)
    (i : ActualE0PairIndex) :
    (d.actualQuotientRoster P hPE).left i = Ideal.Quotient.mk P (d.left i) ∧
      (d.actualQuotientRoster P hPE).right i = Ideal.Quotient.mk P (d.right i) := by
  have hL : (d.actualQuotientRoster P hPE).left i = Ideal.Quotient.mk P (d.left i) := by
    change Ideal.Quotient.mk P (d.rotation i.2) * Ideal.Quotient.mk P (d.seed i.1) =
      Ideal.Quotient.mk P (d.rotation i.2*d.seed i.1)
    exact (map_mul (Ideal.Quotient.mk P) _ _).symm
  have hR : (d.actualQuotientRoster P hPE).right i = Ideal.Quotient.mk P (d.right i) := by
    change Ideal.Quotient.mk P (d.quotient i.1) * (d.actualQuotientRoster P hPE).left i =
      Ideal.Quotient.mk P (d.quotient i.1*d.left i)
    rw [hL, map_mul]
  exact ⟨hL,hR⟩

local instance : Fact (Nat.Prime 1021) := ⟨PaperIFiveSextic.prime1021⟩

include d in
/-- The actual common choice of P permitted by the E0 going-down result;
the explicit flat model and its residue reads stay as inputs. -/
theorem exists_actualQuotientRoster_samePrime [Module.Flat ℤ R] :
    ∃ (P : Ideal R) (hPE : P ≤ RingHom.ker red), P.IsPrime ∧
      P.LiesOver (⊥ : Ideal ℤ) ∧
      Nonempty (ActualE0FiveLiftRoster (R ⧸ P) (actualQuotientResidue P hPE)) := by
  obtain ⟨P,hPE,hP,h0⟩ :=
    PaperISexticLift.singlePrime (A := R) (F := PaperIFiveSextic.F) red
  exact ⟨P,hPE,hP,h0,⟨d.actualQuotientRoster P hPE⟩⟩

end EPIPaperISexticProj.ActualE0FiveLiftRoster
