import EPI.NormalArcLine

/-! Keeping the nine double points fixed preserves a pencil of sextics. At least one member passes through an arbitrary tenth point. -/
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

variable {σ : PowerSeries K →+* L}

variable {u : Motion K} {x dx : K} {h : Function.Injective σ}
open EPIShared.ActualAtSitesMatrix Module

def nine := systemClass 3 0 1
def twiceNine := systemClass 6 0 2

theorem nine_primitive : Primitive nine := by
  refine ⟨⟨by decide +kernel,?_,?_⟩,entryMap 1,rfl⟩
  · simp [norm_formula,nine,systemClass,Fin.sum_univ_succ]
  · simp [k_formula,nine,systemClass,Fin.sum_univ_succ]

theorem nine_add : nine + nine = twiceNine := by
  ext i
  · rfl
  · by_cases t : i = 0 <;> simp [nine,twiceNine,systemClass,t]

theorem other_sites {y z : Ten → L × L} (h : ∀ i, i ≠ 0 → y i = z i) :
    sections y twiceNine ≤ sections z twiceNine := by
  intro g b
  obtain ⟨d,q⟩ := mem_sections.mp b
  refine mem_sections.mpr ⟨d,fun i => ?_⟩
  by_cases t : i = 0
  · subst i
    simp [ordersOf,twiceNine,systemClass]
  rw [← h i t]
  exact q i

theorem two_sections [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (σ : PowerSeries K →+* L) (s : FixedNine u) :
    finrank L (sections (linearArc σ (site (point e)) u) twiceNine) = 2 := by
  have y := nine_primitive.sample_pencil e
  rw [nine_add,h0_eq (show 0 ≤ twiceNine.1 by decide),sections,system_dimension] at y
  have k := fun i (d : i ≠ 0) => fixed_nine σ (site (point e)) s d
  rw [le_antisymm (other_sites k) (other_sites fun i d => (k i d).symm),
    sections,system_dimension,planeDim_extend]
  exact y

theorem impose (d : 1 < finrank L (sections w twiceNine)) : Effective w slow := by
  let M : sections w twiceNine →ₗ[L] L :=
    (aeval (markCoordinate (w 0))).toLinearMap.domRestrict _
  have n : ¬Function.Injective M := by
    intro h
    have b := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_self] at b
    exact d.not_ge b
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at n
  push Not at n
  obtain ⟨g,y,q⟩ := n
  obtain ⟨r,b⟩ := mem_sections.mp g.property
  refine ⟨by decide,g.val,mem_sections.mpr ⟨r,fun i => ?_⟩,fun k => q (Subtype.ext k)⟩
  by_cases t : i = 0
  · subst i
    apply mem_one.mpr
    simpa [M,aeval_eq_eval] using y
  have a := b i
  simpa [ordersOf,twiceNine,slow,systemClass,t] using a

end
end EPI.Incidence.Coble.Normal
