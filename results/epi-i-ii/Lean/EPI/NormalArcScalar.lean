import EPI.NormalFirstOrder

/-! A first-order parameter on a marked place. Reduction with its linear coefficient is a map to the dual numbers. For a function vanishing at the origin, division by the parameter has this linear coefficient as residue. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Torsion
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Image EPI.Leading
variable {e : FieldOfDefinition →+* K}

variable {d m n : ℕ} {P : K × K} {Q : L × L} {U : Vec K}

structure Arc (p : Place S K L) where
  first : S →+* D K
  value : ∀ a, (first a).fst = p.special a
  step : L
  nonzero : step ≠ 0
  divide : ∀ a, p.special a = 0 → Related p (first a).snd (step⁻¹ * p.generic a)

def Lead (A : Arc p) (x dx : K) (b : L) : Prop :=
  ∃ u, A.first u = jet x dx ∧ p.generic u = b

variable {A : Arc p} {x dx y dy : K} {b c : L}

theorem Lead.zero (A : Arc p) : Lead A 0 0 0 := ⟨0,map_zero _,map_zero _⟩
theorem Lead.one (A : Arc p) : Lead A 1 0 1 := ⟨1,map_one _,map_one _⟩

theorem Lead.related (h : Lead A x dx b) : Related p x b := by
  obtain ⟨a,l,k⟩ := h
  exact ⟨a,by rw [← A.value,l,jet_fst],k⟩

theorem Lead.slope (h : Lead A 0 dx b) : Related p dx (A.step⁻¹ * b) := by
  obtain ⟨a,l,rfl⟩ := h
  have q := A.divide a (by rw [← A.value,l,jet_fst])
  rwa [l,jet_snd] at q

theorem Lead.vanish (h : Lead A x dx 0) : dx = 0 := by
  obtain ⟨a,l,r⟩ := h
  have q := p.inj (r.trans (map_zero _).symm)
  rw [q,map_zero] at l
  exact congrArg TrivSqZeroExt.snd l.symm

theorem Lead.add (h : Lead A x dx b) (k : Lead A y dy c) :
    Lead A (x+y) (dx+dy) (b+c) := by
  obtain ⟨u,l,rfl⟩ := h
  obtain ⟨v,m,rfl⟩ := k
  exact ⟨u+v,by rw [map_add,l,m];rfl,map_add _ _ _⟩

theorem Lead.mul (h : Lead A x dx b) (k : Lead A y dy c) :
    Lead A (x*y) (x*dy+y*dx) (b*c) := by
  obtain ⟨u,l,rfl⟩ := h
  obtain ⟨v,m,rfl⟩ := k
  exact ⟨u*v,by rw [map_mul,l,m,jet_mul],map_mul _ _ _⟩

theorem Lead.sum {ι : Type*} (s : Finset ι) {f g : ι → K} {l : ι → L}
    (h : ∀ i ∈ s, Lead A (f i) (g i) (l i)) :
    Lead A (∑ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lead.zero A
  | @insert i s d t =>
    rw [sum_insert d,sum_insert d,sum_insert d]
    exact (h i (mem_insert_self _ _)).add (t fun j k => h j (mem_insert_of_mem k))

def ArcMotion (A : Arc p) (v : Ten → K × K) (w : Ten → L × L) (u : Motion K) :=
  ∀ i j, Lead A (markCoordinate (v i) j) (u i j) (markCoordinate (w i) j)

theorem ArcMotion.marks {u : Motion K} (h : ArcMotion A v w u) : MarkedPair p v w :=
  fun i => ⟨(h i 0).related,(h i 1).related⟩

end
end EPI.Incidence.Coble.Normal
