import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Ring

/-! Paper I §13.3. The normalized affine seam for the actual pencil
(y²,1): the special equation is (z−y²)v=0. This is the local
two-arm algebra, not construction of the marked global DVR family. -/
noncomputable section
namespace EPIPaperISexticProj
open Polynomial

universe u
variable (K : Type u) [Field K]

abbrev OriginalCobleSeamBase := Polynomial (Polynomial K)
abbrev OriginalCobleSeamRing := Polynomial (OriginalCobleSeamBase K)

local instance originalCobleSeamRingCommRing : CommRing (OriginalCobleSeamRing K) :=
  inferInstanceAs (CommRing (Polynomial (Polynomial (Polynomial K))))

private theorem originalCobleSeamSpan_mem_iff (f g : OriginalCobleSeamRing K) :
    f ∈ (Ideal.span ({g} : Set (OriginalCobleSeamRing K))) ↔ g ∣ f :=
  Ideal.mem_span_singleton (x := f) (y := g)

/-- z−y² in the affine chart of the quoted ruled surface. -/
def originalCobleSeamGraph : OriginalCobleSeamBase K :=
  Polynomial.X - Polynomial.C ((Polynomial.X : K[X])^2)

private theorem originalCobleSeamGraph_ne_zero : originalCobleSeamGraph K ≠ 0 := by
  intro h
  have he : (Polynomial.X : OriginalCobleSeamBase K) =
      Polynomial.C ((Polynomial.X : K[X])^2) := sub_eq_zero.mp h
  exact Polynomial.X_ne_C _ he

/-- The exceptional ruled arm W is cut by the chosen exceptional parameter v. -/
def originalCobleSeamRuledArmIdeal : Ideal (OriginalCobleSeamRing K) :=
  Ideal.span {Polynomial.X}

/-- The strict old arm is cut by the transformed disk parameter z−y². -/
def originalCobleSeamStrictArmIdeal : Ideal (OriginalCobleSeamRing K) :=
  Ideal.span {Polynomial.C (originalCobleSeamGraph K)}

def originalCobleSeamSpecialIdeal : Ideal (OriginalCobleSeamRing K) :=
  Ideal.span {Polynomial.C (originalCobleSeamGraph K) * Polynomial.X}

/-- The scheme-theoretic union on this original monomial-pencil chart,
    not a disjoint union and not merely the reduced support. -/
theorem originalCobleSeamIdeal_inter :
    originalCobleSeamStrictArmIdeal K ⊓ originalCobleSeamRuledArmIdeal K =
      originalCobleSeamSpecialIdeal K := by
  ext f
  change f ∈ (Ideal.span {Polynomial.C (originalCobleSeamGraph K)} ⊓
    Ideal.span {Polynomial.X} : Ideal (OriginalCobleSeamRing K)) ↔
    f ∈ (Ideal.span {Polynomial.C (originalCobleSeamGraph K) * Polynomial.X} :
      Ideal (OriginalCobleSeamRing K))
  constructor
  · intro hf
    obtain ⟨g,hg⟩ := (originalCobleSeamSpan_mem_iff K f (Polynomial.C (originalCobleSeamGraph K))).mp hf.1
    obtain ⟨r,hr⟩ := (originalCobleSeamSpan_mem_iff K f Polynomial.X).mp hf.2
    have hf₀ : f.eval 0 = 0 := by
      rw [hr, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
    have he : originalCobleSeamGraph K * g.eval 0 = 0 := by
      have h := congrArg (Polynomial.eval (0 : OriginalCobleSeamBase K)) hg
      simpa only [hf₀, Polynomial.eval_mul, Polynomial.eval_C] using h.symm
    have hg₀ : g.eval 0 = 0 :=
      (mul_eq_zero.mp he).resolve_left (originalCobleSeamGraph_ne_zero K)
    have hx : (Polynomial.X : OriginalCobleSeamRing K) ∣ g := by
      have h := (Polynomial.dvd_iff_isRoot (a := (0 : OriginalCobleSeamBase K))).mpr hg₀
      simpa only [map_zero, sub_zero] using h
    obtain ⟨q,hq⟩ := hx
    exact (originalCobleSeamSpan_mem_iff K f (Polynomial.C (originalCobleSeamGraph K) * Polynomial.X)).mpr ⟨q,
      hg.trans ((congrArg (fun z => Polynomial.C (originalCobleSeamGraph K)*z) hq).trans
        (mul_assoc _ _ _).symm)⟩
  · intro hf
    obtain ⟨g,hg⟩ := (originalCobleSeamSpan_mem_iff K f
      (Polynomial.C (originalCobleSeamGraph K) * Polynomial.X)).mp hf
    exact ⟨(originalCobleSeamSpan_mem_iff K f (Polynomial.C (originalCobleSeamGraph K))).mpr
        ⟨Polynomial.X*g, hg.trans (mul_assoc _ _ _)⟩,
      (originalCobleSeamSpan_mem_iff K f Polynomial.X).mpr
        ⟨Polynomial.C (originalCobleSeamGraph K)*g, hg.trans (by ring)⟩⟩

abbrev OriginalCobleSeamSpecialFiber := OriginalCobleSeamRing K ⧸ originalCobleSeamSpecialIdeal K

def originalCobleSeamToRuledArm :
    OriginalCobleSeamSpecialFiber K →+*
      (OriginalCobleSeamRing K ⧸ originalCobleSeamRuledArmIdeal K) :=
  Ideal.Quotient.factor (show originalCobleSeamSpecialIdeal K ≤ originalCobleSeamRuledArmIdeal K
    from (originalCobleSeamIdeal_inter K).ge.trans inf_le_right)

def originalCobleSeamToStrictArm :
    OriginalCobleSeamSpecialFiber K →+*
      (OriginalCobleSeamRing K ⧸ originalCobleSeamStrictArmIdeal K) :=
  Ideal.Quotient.factor (show originalCobleSeamSpecialIdeal K ≤ originalCobleSeamStrictArmIdeal K
    from (originalCobleSeamIdeal_inter K).ge.trans inf_le_left)

/-- Genuine restriction to the two components is joint-injective on
the modeled special affine fiber. This is not restriction to W alone. -/
theorem originalCobleSeamArmRestrictions_injective :
    Function.Injective (fun f : OriginalCobleSeamSpecialFiber K =>
      (originalCobleSeamToRuledArm K f, originalCobleSeamToStrictArm K f)) := by
  intro f g h
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective f
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective g
  have h₀ : Ideal.Quotient.mk (originalCobleSeamRuledArmIdeal K) p =
      Ideal.Quotient.mk (originalCobleSeamRuledArmIdeal K) q :=
    congrArg Prod.fst h
  have h₁ : Ideal.Quotient.mk (originalCobleSeamStrictArmIdeal K) p =
      Ideal.Quotient.mk (originalCobleSeamStrictArmIdeal K) q :=
    congrArg Prod.snd h
  apply Ideal.Quotient.eq.mpr
  rw [← originalCobleSeamIdeal_inter K]
  exact ⟨Ideal.Quotient.eq.mp h₁, Ideal.Quotient.eq.mp h₀⟩

end EPIPaperISexticProj
