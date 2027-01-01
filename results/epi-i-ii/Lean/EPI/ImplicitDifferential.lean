import EPI.ImplicitExpression

/-! Linearization directly by evaluation in the dual numbers. No enumeration or choice of a square minor is built into the lifting theorem. -/
namespace EPI.Incidence.Implicit
noncomputable section
set_option autoImplicit false

variable {ι κ : Type*} {K : Type*} [Field K] {A B : Type*} [CommRing A] [CommRing B]
variable {n : ℕ} {u v : ι → K}

variable {F : κ → Expression ι}

theorem first (x u : ι → K) (P : Expression ι) :
    (atValue 0 (vary x u) P).fst = atValue 0 x P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [number,number,jet_int];rfl
  | add a b l t => simp [l,t]
  | mul_X a i l => cases i <;> simp [l,vary]

def derivative (x : ι → K) (P : Expression ι) : (ι → K) →ₗ[K] K where
  toFun v := (atValue 0 (vary x v) P).snd
  map_add' v w := by
    induction P using MvPolynomial.induction_on with
    | C c => simp [jet_int]
    | add a b l t => simp only [map_add,TrivSqZeroExt.snd_add,l,t];abel
    | mul_X a i l =>
      cases i
      · simp
      simp only [map_mul,input,TrivSqZeroExt.snd_mul,first,l,vary,jet_fst,jet_snd,Pi.add_apply]
      simp [mul_add];ring
  map_smul' c v := by
    induction P using MvPolynomial.induction_on with
    | C a => simp [jet_int]
    | add a b l t => simp only [map_add,TrivSqZeroExt.snd_add,l,t,smul_add]
    | mul_X a i l =>
      cases i
      · simp
      simp only [map_mul,input,TrivSqZeroExt.snd_mul,first,l,vary,jet_fst,jet_snd,Pi.smul_apply]
      simp;ring

def run (F : κ → Expression ι) (h : A) (x : ι → A) (i : κ) : A := atValue h x (F i)
def differential (F : κ → Expression ι) (x : ι → K) : (ι → K) →ₗ[K] (κ → K) :=
  LinearMap.pi (fun k => derivative x (F k))

theorem formula (F : κ → Expression ι) (x v : ι → K) :
    run F 0 (vary x v) = vary (run F 0 x) (differential F x v) :=
  funext fun i => TrivSqZeroExt.ext (first x v (F i)) rfl

theorem onto_iff (a : run F 0 u = 0) :
    Function.Surjective (differential F u) ↔
      ∀ b : κ → K, ∃ v, run F 0 (vary u v) = eps ∘ b := by
  simp_rw [formula,a]
  constructor
  · intro t b
    obtain ⟨v,rfl⟩ := t b
    exact ⟨v,rfl⟩
  intro t b
  obtain ⟨v,k⟩ := t b
  exact ⟨v,funext fun i => scalar_eps.mp (congrFun k i)⟩

end
end EPI.Incidence.Implicit
