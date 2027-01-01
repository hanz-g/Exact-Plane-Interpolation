import EPI.BridgeDual

/-! Arithmetic of homogeneous first variations, including products of all branch factors. -/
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

def form (n : ℕ) (p : D (Bin K)) := p.fst.IsHomogeneous n ∧ p.snd.IsHomogeneous n

theorem form.add (a : form n f) (b : form n g) : form n (f+g) :=
  ⟨a.1.add b.1,a.2.add b.2⟩

theorem form.sub (a : form n f) (b : form n g) : form n (f-g) :=
  ⟨a.1.sub b.1,a.2.sub b.2⟩

theorem form.mul (a : form n f) (b : form m g) : form (n+m) (f*g) := by
  change form _ (jet f.fst f.snd * jet g.fst g.snd)
  rw [jet_mul,mul_comm g.fst f.snd]
  exact ⟨a.1.mul b.1,(a.1.mul b.2).add (a.2.mul b.1)⟩

theorem form.prod {ι : Type*} (s : Finset ι) (p : ι → D (Bin K))
    (h : ∀ i ∈ s, form n (p i)) : form (s.card*n) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [card_empty,zero_mul,prod_empty]
    exact ⟨isHomogeneous_one ..,isHomogeneous_zero ..⟩
  | @insert i s hi hs =>
    rw [card_insert_of_notMem hi,Nat.succ_mul,add_comm,prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (hs fun j t => h j (mem_insert_of_mem t))

def dc (v : D K) := jet (C v.fst : Bin K) (C v.snd)
def fixed (P : Bin K) := jet P 0

theorem form_dc (v : D K) : form 0 (dc v) := ⟨isHomogeneous_C ..,isHomogeneous_C ..⟩
theorem form_fixed (p : P.IsHomogeneous m) : form m (fixed P) :=
  ⟨p,isHomogeneous_zero ..⟩

@[simp] theorem eval_dc (u v : D K) : deval u (dc v) = v := by
  rw [dc,eval_jet,pair_const,aeval_C]
  apply TrivSqZeroExt.ext
  · exact add_zero _
  exact zero_add _

@[simp] theorem eval_fixed (u : D K) (P : Bin K) :
    deval u (fixed P) = aeval ![u,1] P := by
  rw [fixed,eval_jet,map_zero,show eps (0:K) = 0 from rfl,add_zero]

def origin (K : Type*) [Field K] : D (Bin K) →+* Bin K :=
  (TrivSqZeroExt.fstHom (Bin K) (Bin K) (Bin K)).toRingHom

@[simp] theorem origin_fixed (P : Bin K) : origin K (fixed P) = P := rfl
@[simp] theorem origin_dc (v : D K) : origin K (dc v) = C v.fst := rfl

end
end EPI.Incidence.Coble.Bridge
