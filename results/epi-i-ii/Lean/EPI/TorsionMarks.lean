import EPI.TorsionJetLift
import EPI.TorsionReflection
import EPI.CobleFamily

/-! Specialization of marked coordinates and lifting the kernel of the original jet matrix in the packed homogeneous coordinates. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open EPIShared.ActualAtSitesMatrix BiranII

def MarkedPair (p : Place S K L) (v : Ten → K × K) (w : Ten → L × L) :=
  ∀ i, Related p (v i).1 (w i).1 ∧ Related p (v i).2 (w i).2

theorem MarkedPair.fibers (t : MarkedPair p v w) :
    ∃ z, fiber p.special z = v ∧ fiber p.generic z = w := by
  choose x a b using fun i => (t i).1
  choose y c d using fun i => (t i).2
  exact ⟨fun i => (x i,y i),funext fun i => Prod.ext (a i) (c i),
    funext fun i => Prod.ext (b i) (d i)⟩

theorem MarkedPair.specializes (t : MarkedPair p v w) : Specializes w v := by
  obtain ⟨z,rfl,rfl⟩ := t.fibers
  exact marked_specializes z _ _ p.inj

theorem MarkedPair.dim (t : MarkedPair p v w) : Dominates v w :=
  t.specializes.dim

theorem MarkedPair.inj (t : MarkedPair p v w) (h : Function.Injective v) :
    Function.Injective w := by
  intro i j e
  have r := t i
  rw [e] at r
  exact h (Prod.ext (r.1.unique (t j).1) (r.2.unique (t j).2))

def jetMatrix (v : Ten → K × K) (n : Ten → ℕ) (d : ℕ) :=
  (universalMatrix ℤ n d).map (specialize v)

theorem MarkedPair.entries (t : MarkedPair p v w) (n : Ten → ℕ) (d : ℕ) :
    Entries p (jetMatrix v n d) (jetMatrix w n d) := by
  obtain ⟨z,rfl,rfl⟩ := t.fibers
  unfold jetMatrix
  rw [specialize_fiber,specialize_fiber]
  exact fun i j => ⟨evaluateFamily z (universalMatrix ℤ n d i j),rfl,rfl⟩

theorem jet_apply (n : Ten → ℕ) (v : Ten → K × K) (d : ℕ) (c : Lower K d) :
    (jetMatrix v n d).mulVec (packSource K d c) = packTarget K n (atSites n v d c) := by
  unfold jetMatrix
  rw [specialize_matrix]
  exact universalMatrix_mulVec_atSites n v d c

theorem jet_full {n : Ten → ℕ} {d : ℕ} (t : Function.Surjective (atSites n v d)) :
    Function.Surjective (jetMatrix v n d).mulVec := by
  intro y
  obtain ⟨z,rfl⟩ := (packTarget K n).surjective y
  obtain ⟨c,rfl⟩ := t z
  exact ⟨_,jet_apply n v d c⟩

end
end EPI.Incidence.Coble.Torsion
