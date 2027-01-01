import EPIPaperICommonNullPrimeUnique093

/-! I, Lemma 4.2. All prime divisors, unique members and free double system on the original joint surface. -/

namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal Cusp
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs BlowBase
open TwoWeights.Lattice
attribute [local instance] Hartogs.over MvPolynomial.gradedAlgebra
open Scheme.IdealSheafData TopologicalSpace Order
open EPI.PolynomialJet Bridge IntegralFiber
open Copies (SpecOf)
open TauCeti.AlgebraicGeometry (CodimensionOnePoint)
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Image

open TauCeti.AlgebraicGeometry (SchemeWeilDivisor)
open TauCeti.AlgebraicGeometry (projectiveLine)
attribute [local instance] overClosed

section
/-! Paper I, Lemma 4.2 with representatives, actual support, the full linear system and its global generation. -/
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {P : Fin 2 → Geometric K}
variable {T : FastContacts.Family e v f}
variable (H : LocalModel e v f s P T)

/-- Lemma 4.2 on the joint surface. We use the orthogonality
condition in the last clause, so no choice of integral coordinates
for a real ray is required. The equality of primitive projections
forces the multiplier to be one. -/
theorem lemma_4_2 :
    let i := H.rigid.1.marks.inj (sites_injective e)
    (∀ r : CodimensionOnePoint (general v), projection (primeVector i r) ≠ 0) ∧
    ∀ F : Div, Primitive F →
      ∃ x y : CodimensionOnePoint (general v),
        UniqueMember i F x ∧ curveGenus (Geometric K) (closureIdeal x).subscheme = 1 ∧
        UniqueMember i (F+Coble.canonical) y ∧ IsExceptionalCurve i y ∧
        ∀ r : CodimensionOnePoint (general v), 0 < Kdot (primeVector i r) →
          pair F (projection (primeVector i r)) = 0 →
          projection (primeVector i r) = F ∧ Kdot (primeVector i r) = 1 ∧
          primeVector i r = F-Coble.canonical ∧ FreeDouble i F x y r := by
  intro i
  refine ⟨joint_codim_ne_zero H,?_⟩
  intro F u
  obtain ⟨x,y,h,g,_,_,m,n⟩ := actual_original_joint_primitive_integral_representatives H F u
  have a := u.toNull
  have b : Primitive (projection F) := a.fixed.symm ▸ u
  have c : Primitive (projection (F+Coble.canonical)) := by rw [a.shifted]; exact u
  refine ⟨x,y,unique_member i H.rigid.1.strict_bound b h m,codim_elliptic i x a h,
    unique_member i H.rigid.1.strict_bound c g n,codim_exceptional i y a g,?_⟩
  intro r k z
  have t := codim_orthogonal H r u k z
  refine ⟨t.projected,t.positive,t.member,free_double i a h g ?_ t.pencil⟩
  exact (codim_vector i r).trans (congrArg (signed i) t.member)
end

section
/-! Recover the literal real multiplier on the ray from the plane degree. -/
/-- The literal real-scalar hypothesis of the statement implies the
orthogonality hypothesis. The forward implication needs no positivity. -/
theorem real_null_multiple {F A : Div} (a : Null F) {q : ℝ}
    (hd : (A.1 : ℝ) = q * F.1)
    (hm : ∀ j, (A.2 j : ℝ) = q * F.2 j) : pair F A = 0 := by
  have e : (pair F A : ℝ) = q * Coble.norm F := by
    simp only [Coble.norm,pair,Int.cast_sub,Int.cast_mul,Int.cast_sum,hd,hm,
      mul_sub,Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  rw [a.square,Int.cast_zero,mul_zero] at e
  exact_mod_cast e

theorem real_multiplier_one {F A : Div} (a : Null F) {q : ℝ}
    (hd : (A.1 : ℝ) = q * F.1) (h : A = F) : q = 1 := by
  have p : (0 : ℝ) < F.1 := by exact_mod_cast a.degree
  exact mul_right_cancel₀ p.ne' (hd.symm.trans (by rw [h,one_mul]))
end

section
/-! Paper I, Lemma 4.2 on the original real ray. -/
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {P : Fin 2 → Geometric K}
variable {T : FastContacts.Family e v f}
variable (H : LocalModel e v f s P T)

/-- The last assertion of Lemma 4.2 with the actual real multiplier
and the two members of the complete linear system. -/
theorem lemma_4_2_real {F : Div} (u : Primitive F) (r : CodimensionOnePoint (general v))
    (q : ℝ) :
    let i := H.rigid.1.marks.inj (sites_injective e)
    let R := primeVector i r
    0 < Kdot R → ((projection R).1 : ℝ) = q * F.1 →
    (∀ j, ((projection R).2 j : ℝ) = q * F.2 j) →
      q = 1 ∧ Kdot R = 1 ∧ R = F-Coble.canonical ∧
        ∃ x y, UniqueMember i F x ∧ UniqueMember i (F+Coble.canonical) y ∧ FreeDouble i F x y r := by
  intro i R k hd hm
  obtain ⟨x,y,h,_,g,_,t⟩ := (lemma_4_2 H).2 F u
  obtain ⟨p,n,b,l⟩ := t r k (real_null_multiple u.toNull hd hm)
  exact ⟨real_multiplier_one u.toNull hd p,n,b,x,y,h,g,l⟩
end

end
end EPI.Incidence.Coble.GeometricNef
