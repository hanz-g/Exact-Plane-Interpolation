import EPI.BridgeEndpoint

/-! Evaluation at a moving contact. If the old polynomial is identically zero, movement of the contact contributes no term to the first variation. -/
namespace EPI.Incidence.Coble.Bridge
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees Image MvPolynomial
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {m n : ℕ}

variable {s q P : Bin K} {F G : Bin (Bin K)}
variable {x : Point K} {e : FieldOfDefinition →+* K} {a b : K}

variable {l : EPI.Incidence.value Marked.system x = 0} {o : Marked.Open x}

open Module

variable {u v : D K} {dx : Point K} {f g : D (Bin K)}

theorem eps_sq (K : Type*) [Field K] : eps (1:K) * eps 1 = 0 := by
  rw [scale_eps]
  simp [eps]

def deval (u : D K) : D (Bin K) →+* D K where
  toFun p := aeval ![u,1] p.fst + eps 1 * aeval ![u,1] p.snd
  map_zero' := by simp
  map_one' := by simp
  map_add' f g := by simp;ring
  map_mul' f g := by
    obtain ⟨p,q⟩ := f
    obtain ⟨r,s⟩ := g
    change aeval _ (jet p q * jet r s).fst + eps 1 * aeval _ (jet p q * jet r s).snd = _
    rw [jet_mul,jet_fst,jet_snd,map_mul,map_add,map_mul,map_mul]
    change _ = (aeval ![u,1] p + eps 1 * aeval ![u,1] q) *
      (aeval ![u,1] r + eps 1 * aeval ![u,1] s)
    linear_combination -(aeval ![u,1] q * aeval ![u,1] s) * eps_sq K

theorem aeval_fst (u : D K) (P : Bin K) :
    (aeval ![u,1] P).fst = atPair u.fst 1 P := by
  have l : (TrivSqZeroExt.fstHom K K K).comp (aeval ![u,1]) = aeval ![u.fst,1] := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    fin_cases i <;> rfl
  exact DFunLike.congr_fun l P

theorem eval_jet (u : D K) (p q : Bin K) :
    deval u (jet p q) = aeval ![u,1] p + eps (atPair u.fst 1 q) := by
  change _ + eps 1 * aeval ![u,1] q = _
  rw [mul_comm,scale_eps,aeval_fst,mul_one]
  rfl

theorem eval_error (u : D K) (h : f.fst = 0) :
    deval u f = eps (atPair u.fst 1 f.snd) := by
  change deval u (jet f.fst f.snd) = _
  rw [eval_jet,h,map_zero,zero_add]

end
end EPI.Incidence.Coble.Bridge
