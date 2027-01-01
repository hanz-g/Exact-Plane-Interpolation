import EPI.NormalAsymmetry

/-! Perturbations of the sextic that preserve each old value. Multiplication by a quartic tests whether their decic jets can be filled by a global polynomial. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Cusp
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

open Module
variable {e : FieldOfDefinition →+* K} {d m n : ℕ} {a : Div}

variable {i : Fin 9} {j : Ten} {b : Branch} {Q U : H 2 K}

abbrev LocalData (K : Type*) [Field K] := Ten → R K

def moving (v : Ten → K × K) : Submodule K (LocalData K) where
  carrier := {u | ∀ i, u i ∈ markedIdeal (v i)^1}
  zero_mem' _ := Ideal.zero_mem _
  add_mem' a b i := Ideal.add_mem _ (a i) (b i)
  smul_mem' c _ a i := Submodule.smul_mem ((markedIdeal (v i)^1 : Ideal (R K)).restrictScalars K)
    c (a i)

def Fill (v : Ten → K × K) (a : Div) (u : LocalData K) :=
  ∃ r ∈ ambient K a.1.toNat, ∀ i, r - u i ∈ markedIdeal (v i) ^ ordersOf a i

def scale (f : R K) (u : LocalData K) : LocalData K := fun i => f * u i

def isolate (j : Ten) (g : R K) : LocalData K := fun i => if i=j then g else 0

theorem isolate_mem {g : R K} (t : g ∈ markedIdeal (v j) ^ 1) : isolate j g ∈ moving v := by
  intro i
  by_cases b : i = j
  · subst i;simpa [isolate] using t
  simp [isolate,b]

theorem multiply_fill {u : LocalData K} (h : Fill v J u) (b : f ∈ sections v Cusp.quartic) :
    Fill v decic (scale f u) := by
  obtain ⟨r,l,a⟩ := h
  obtain ⟨m,t⟩ := mem_sections.mp b
  refine ⟨f*r,?_,fun i => ?_⟩
  · rw [mem_restrictTotalDegree] at l ⊢
    exact (totalDegree_mul _ _).trans (show f.totalDegree+r.totalDegree ≤ 4+6 from Nat.add_le_add m l)
  rw [scale,← mul_sub]
  have e : ordersOf decic i = ordersOf Cusp.quartic i + ordersOf J i := by
    by_cases d : i = 0 <;> simp [ordersOf,decic,Cusp.quartic,J,systemClass,d]
  rw [e,pow_add]
  exact Ideal.mul_mem_mul (t i) (a i)

theorem decic_contact {G : H 3 K} (e : FieldOfDefinition →+* K)
    (l : ordered j = some i) (h : F.IsHomogeneous 4) (z : G.IsHomogeneous 6)
    (t : Fill (site (point e)) decic (scale (affine F) (isolate j (affine G)))) :
    ∃ H : Image.H 3 K, H.IsHomogeneous 10 ∧
      (∀ k, k ≠ j → affine H ∈ markedIdeal (site (point e) k) ^ ordersOf decic k) ∧
      ∀ b, ell (point e) (some i,b)^3 ∣ pull (point e) H - pull (point e) F * pull (point e) G := by
  obtain ⟨r,d,u⟩ := t
  rw [mem_restrictTotalDegree] at d
  obtain ⟨H,a,rfl⟩ := lift_form (show r.totalDegree ≤ 10 from d)
  refine ⟨H,a,fun k q => by simpa [scale,isolate,q] using u k,fun b => ?_⟩
  have s : j ≠ 0 := fun c => by subst j;change none = some i at l;contradiction
  have m : affine (H-F*G) ∈ markedIdeal (site (point e) j) ^ 3 := by
    simpa [scale,isolate,s,decic,ordersOf,systemClass] using u j
  rw [← map_mul,← map_sub,← l]
  exact branch_order (a.sub (h.mul z)) m (origin_divides e j b)

end
end EPI.Incidence.Coble.Normal
