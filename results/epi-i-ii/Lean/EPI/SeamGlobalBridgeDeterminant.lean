import EPI.SeamCopiesComponents

/-! The two splitting determinants still generate the unit ideal on every strict-transform parameter patch. -/
namespace EPI.Incidence.Coble.GlobalBridge
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
open EPI.Incidence.Coble.LineScheme EPI.Incidence.Coble.Copies
open EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.SplitSections EPI.Incidence.Coble.NodeLocal
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPI.Incidence.Coble.ParameterOpen
variable {e : FieldOfDefinition →+* K} {F : H 3 K} {i k : Fin 2}
variable {U W : ParameterOpen.Window e F} {Q Q' : NormalBase.Quartics (point e)}
open EPI.Incidence.Coble.ProjectiveRows
variable (U : ParameterOpen.Window e F) (Q : NormalBase.Quartics (point e)) (i : Fin 2)
def first (K : Type u) [Field K] (b : Bool) : K := if b then 0 else 1

def second (K : Type u) [Field K] (b : Bool) : K := if b then 1 else 0

def factor (b : Bool) : Surface (U.piece Q i) :=
  baseDet e U.fast U.slow (ParameterOpen.project (U.piece Q i)).toRingHom
    (first K b) (second K b)

theorem center_eq : ParameterOpen.project (U.piece Q i) (residualBase U.fast) = 0 :=
  relation _

theorem mask_inv : IsUnit (ParameterOpen.project (U.piece Q i) U.mask) := t_unit _

theorem two_factors [CharZero K] [IsAlgClosed K] :
    Ideal.span {factor U Q i false,factor U Q i true} = ⊤ := by
  let ρ := (ParameterOpen.project (U.piece Q i)).toRingHom
  obtain ⟨φ,h⟩ := through_basic (ρ:=ρ) (D:=U.fast) (d:=U.mask) (center_eq U Q i) (mask_inv U Q i)
  have t := congrArg (Ideal.map φ) (U.chart.bridges.regular.cover U.admissible)
  rw [Ideal.map_span,Ideal.map_top,Set.image_insert_eq,Set.image_singleton] at t
  unfold baseDet at t
  rw [← RingHom.comp_apply,← RingHom.comp_apply,h] at t
  exact t

theorem has_factor [CharZero K] [IsAlgClosed K] (x : PrimeSpectrum (Surface (U.piece Q i))) :
    ∃ b : Bool, factor U Q i b ∉ x.asIdeal := by
  by_contra! h
  apply x.isPrime.ne_top
  apply top_unique
  rw [← two_factors U Q i,Ideal.span_le]
  intro a ha
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  rcases ha with rfl|rfl
  · exact h false
  · exact h true

end
end EPI.Incidence.Coble.GlobalBridge
