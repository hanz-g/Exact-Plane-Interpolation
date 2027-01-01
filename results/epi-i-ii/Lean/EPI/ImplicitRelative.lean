import EPI.RigidityPair

/-! Linearization at a fixed arbitrary parameter, including base change to the two fibers of a local ring. -/
namespace EPI.Incidence.Implicit
noncomputable section
set_option autoImplicit false

variable {ι κ : Type*} {K : Type*} [Field K] {A B : Type*} [CommRing A] [CommRing B]

def dualMap (ρ : A →+* B) : D A →+* D B where
  toFun p := jet (ρ p.fst) (ρ p.snd)
  map_one' := TrivSqZeroExt.ext (map_one _) (map_zero _)
  map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero _)
  map_add' a b := TrivSqZeroExt.ext (map_add _ _ _) (map_add _ _ _)
  map_mul' a b := by
    refine TrivSqZeroExt.ext (map_mul _ _ _) ?_
    change ρ (a.fst*b.snd+a.snd*b.fst) = ρ a.fst * ρ b.snd + ρ a.snd * ρ b.fst
    rw [map_add,map_mul,map_mul]

theorem primal (h : A) (x u : ι → A) (P : Expression ι) :
    (atValue (jet h 0) (vary x u) P).fst = atValue h x P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [number,number];simp
  | add a b l t => simp [l,t]
  | mul_X a i l => cases i <;> simp [l,vary]

def relative (h : A) (x : ι → A) (P : Expression ι) : (ι → A) →ₗ[A] A where
  toFun v := (atValue (jet h 0) (vary x v) P).snd
  map_add' v w := by
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add a b l t => simp only [map_add,TrivSqZeroExt.snd_add,l,t];abel
    | mul_X a i l =>
      cases i
      · simp [l]
      simp only [map_mul,input,TrivSqZeroExt.snd_mul,primal,l,vary,jet_fst,jet_snd,Pi.add_apply]
      simp [mul_add];ring
  map_smul' c v := by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add a b l t => simp only [map_add,TrivSqZeroExt.snd_add,l,t,smul_add]
    | mul_X a i l =>
      cases i
      · simp [l,mul_assoc]
      simp only [map_mul,input,TrivSqZeroExt.snd_mul,primal,l,vary,jet_fst,jet_snd,Pi.smul_apply]
      simp;ring

def linearPart (F : κ → Expression ι) (h : A) (x : ι → A) : (ι → A) →ₗ[A] (κ → A) :=
  LinearMap.pi (fun k => relative h x (F k))

theorem evaluated (F : κ → Expression ι) (h : A) (x u : ι → A) :
    run F (jet h 0) (vary x u) = vary (run F h x) (linearPart F h x u) :=
  funext fun i => TrivSqZeroExt.ext (primal h x u (F i)) rfl

theorem linearPart_map (ρ : A →+* B) (F : κ → Expression ι) (h : A) (x u : ι → A) :
    ρ ∘ linearPart F h x u = linearPart F (ρ h) (ρ ∘ x) (ρ ∘ u) := by
  have k := run_map (dualMap ρ) F (jet h 0) (vary x u)
  have d : dualMap ρ (jet h 0) = jet (ρ h) 0 := congrArg (jet _) (map_zero _)
  rw [d,show dualMap ρ ∘ vary x u = vary (ρ ∘ x) (ρ ∘ u) from rfl] at k
  exact funext fun i => congrArg TrivSqZeroExt.snd (congrFun k i)

theorem linearPart_zero (F : κ → Expression ι) (x : ι → K) :
    linearPart F 0 x = differential F x := rfl

end
end EPI.Incidence.Implicit
