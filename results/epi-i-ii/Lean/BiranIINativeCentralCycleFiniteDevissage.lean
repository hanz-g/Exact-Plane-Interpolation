import BiranIINativeCentralCycleComponentRoster
import BiranIINativeCentralCycleEulerStep
import TauCeti.AlgebraicGeometry.LineBundle.Degree

/-! Paper II Proposition 2.1: exact finite degree dévissage on the
original possibly nonreduced central curve. Successive products of
all reduced component ideals reach zero; the actual Euler steps
telescope into a list of restricted coherent modules fixed before
the line bundle. The rank-to-degree comparison is a separate leaf. -/
namespace BiranII.NativeCentralCycleFiniteDevissage
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.IdealSheafData
open BiranII.NativeCentralCycleComponentRoster BiranII.NativeCentralCycleEulerStep
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]

def centralRestrictedEulerTerm (L : X.Modules)
    (a : irreducibleComponents X × X.IdealSheafData) : ℤ :=
  let I := originalReducedComponentIdeal X a.1
  letI : I.subscheme.Over (Spec (CommRingCat.of k)) :=
    ⟨I.subschemeι ≫ X ↘ Spec (CommRingCat.of k)⟩
  centralTwistEulerDelta k ((Scheme.Modules.pullback I.subschemeι).obj L)
    ((Scheme.Modules.pullback I.subschemeι).obj a.2.sheaf)

private theorem delta_top_ideal (L : InvertibleSheaf X) :
    centralTwistEulerDelta k L.obj (⊤ : X.IdealSheafData).sheaf = L.eulerDegree k := by
  let e := asIso (⊤ : X.IdealSheafData).sheafι
  let e' : L.obj ⊗ (⊤ : X.IdealSheafData).sheaf ≅ L.obj :=
    whiskerLeftIso L.obj e ≪≫ ρ_ L.obj
  rw [centralTwistEulerDelta,eulerCharBelow_congr k e' 2,eulerCharBelow_congr k e 2,
    InvertibleSheaf.eulerDegree_eq_sub_unit]

private theorem delta_bot_ideal (L : InvertibleSheaf X) :
    centralTwistEulerDelta k L.obj (⊥ : X.IdealSheafData).sheaf = 0 := by
  have hZ : IsZero (⊥ : X.IdealSheafData).sheaf := isZero_sheaf_bot
  have hTw : IsZero (L.obj ⊗ (⊥ : X.IdealSheafData).sheaf) :=
    (tensorLeft L.obj).map_isZero hZ
  let _ := subsingleton_cohomology_of_isZero hZ 0
  let _ := subsingleton_cohomology_of_isZero hZ 1
  let _ := subsingleton_cohomology_of_isZero hTw 0
  let _ := subsingleton_cohomology_of_isZero hTw 1
  simp only [centralTwistEulerDelta,eulerCharBelow_two,Module.finrank_zero_of_subsingleton,
    Nat.cast_zero,sub_zero]

variable [IsProper (X ↘ Spec (CommRingCat.of k))]
variable (hDim : topologicalKrullDim X ≤ 1)
include hDim

private theorem factor_finset_euler (s : Finset (irreducibleComponents X)) :
    ∀ J : X.IdealSheafData,
      ∃ cs : List (irreducibleComponents X × X.IdealSheafData),
        ∀ L : InvertibleSheaf X,
          centralTwistEulerDelta k L.obj J.sheaf =
            centralTwistEulerDelta k L.obj
              ((∏ i ∈ s, originalReducedComponentIdeal X i) * J).sheaf +
            (cs.map (centralRestrictedEulerTerm k L.obj)).sum := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro J
    refine ⟨[],fun L => ?_⟩
    simp only [Finset.prod_empty,one_mul,List.map_nil,List.sum_nil,add_zero]
  | @insert a s ha ih =>
    intro J
    let P := originalReducedComponentIdeal X
    obtain ⟨cs,hcs⟩ := ih (P a * J)
    refine ⟨(a,J)::cs,fun L => ?_⟩
    have hStep : centralTwistEulerDelta k L.obj J.sheaf =
        centralTwistEulerDelta k L.obj (P a * J).sheaf +
          centralRestrictedEulerTerm k L.obj (a,J) :=
      actual_native_central_cycle_product_euler_step k hDim (P a) J L
    have hProd : (∏ i ∈ s, P i) * (P a * J) =
        (∏ i ∈ insert a s, P i) * J := by
      rw [Finset.prod_insert ha]
      ac_rfl
    have hTail : centralTwistEulerDelta k L.obj (P a * J).sheaf =
        centralTwistEulerDelta k L.obj ((∏ i ∈ s, P i) * (P a * J)).sheaf +
          (cs.map (centralRestrictedEulerTerm k L.obj)).sum := hcs L
    change centralTwistEulerDelta k L.obj J.sheaf =
      centralTwistEulerDelta k L.obj ((∏ i ∈ insert a s, P i) * J).sheaf +
        (((a,J)::cs).map (centralRestrictedEulerTerm k L.obj)).sum
    rw [hStep,hTail,hProd,List.map_cons,List.sum_cons]
    omega

private theorem factor_power_euler (s : Finset (irreducibleComponents X)) (n : ℕ) :
    ∀ J : X.IdealSheafData,
      ∃ cs : List (irreducibleComponents X × X.IdealSheafData),
        ∀ L : InvertibleSheaf X,
          centralTwistEulerDelta k L.obj J.sheaf =
            centralTwistEulerDelta k L.obj
              ((∏ i ∈ s, originalReducedComponentIdeal X i)^n * J).sheaf +
            (cs.map (centralRestrictedEulerTerm k L.obj)).sum := by
  induction n with
  | zero =>
    intro J
    refine ⟨[],fun L => ?_⟩
    simp only [pow_zero,one_mul,List.map_nil,List.sum_nil,add_zero]
  | succ n ih =>
    intro J
    let P := ∏ i ∈ s, originalReducedComponentIdeal X i
    obtain ⟨cs,hcs⟩ := factor_finset_euler k hDim s J
    obtain ⟨ds,hds⟩ := ih (P * J)
    refine ⟨cs ++ ds,fun L => ?_⟩
    have h₁ : centralTwistEulerDelta k L.obj J.sheaf =
        centralTwistEulerDelta k L.obj (P * J).sheaf +
          (cs.map (centralRestrictedEulerTerm k L.obj)).sum := hcs L
    have h₂ : centralTwistEulerDelta k L.obj (P * J).sheaf =
        centralTwistEulerDelta k L.obj (P^n * (P * J)).sheaf +
          (ds.map (centralRestrictedEulerTerm k L.obj)).sum := hds L
    have hProd : P^n * (P * J) = P^(n+1) * J := by
      rw [pow_succ,mul_assoc]
    change centralTwistEulerDelta k L.obj J.sheaf =
      centralTwistEulerDelta k L.obj (P^(n+1) * J).sheaf +
        ((cs ++ ds).map (centralRestrictedEulerTerm k L.obj)).sum
    rw [h₁,h₂,hProd,List.map_append,List.sum_append]
    omega

/-- The exact original central curve Euler degree is a finite sum
of actual coherent-module differences on its reduced integral
components. The roster and multiplicative filtration are chosen
once, independently of every actual line whose degree is tested. -/
theorem actual_native_central_cycle_finite_devissage :
    ∃ cs : List (irreducibleComponents X × X.IdealSheafData),
      ∀ L : InvertibleSheaf X, L.eulerDegree k =
        (cs.map (centralRestrictedEulerTerm k L.obj)).sum := by
  let _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (CommRingCat.of k))
  obtain ⟨s,_,_,n,_,hNil⟩ := actual_native_central_cycle_component_roster X hDim
  obtain ⟨cs,hcs⟩ := factor_power_euler k hDim s n ⊤
  refine ⟨cs,fun L => ?_⟩
  have h := hcs L
  rw [hNil,bot_mul,delta_top_ideal,delta_bot_ideal,zero_add] at h
  exact h

end
end BiranII.NativeCentralCycleFiniteDevissage
