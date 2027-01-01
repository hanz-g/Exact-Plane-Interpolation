import EPI.NativeSections
import BiranIIBubbleCokernel

/-! The fat-point quotient as an explicit space of Hasse coefficients.
Both sides of the interpolation map are the actual polynomial objects. -/
namespace EPI.PolynomialJet
open EPIOneMarkedRees MvPolynomial BiranII Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K ι : Type*} [Field K] (p : K × K) (m : ℕ)

def readJet : R K →ₗ[K] Lower K m where
  toFun f i j := (shift p f).coeff (index j.val j.rev.val)
  map_add' f g := by
    funext i j
    simp
  map_smul' a f := by
    funext i j
    simp

theorem read_polynomial {d : ℕ} (c : Lower K d) :
    readJet p m (polynomial K d c) = truncatedJet p m d c :=
  funext fun i => funext fun j => coefficient_jet p c i j

theorem read_surj : Function.Surjective (readJet p m) := by
  intro c
  refine ⟨(shift p).symm (polynomial K m c),?_⟩
  funext i j
  change (shift p ((shift p).symm _)).coeff _ = _
  rw [AlgEquiv.apply_symm_apply,polynomial_coeff]

theorem read_kernel : ker (readJet p m) = (markedIdeal p ^ m).restrictScalars K := by
  ext f
  rw [mem_ker]
  change readJet p m f = 0 ↔ f ∈ markedIdeal p ^ m
  rw [marked_iff]
  constructor
  · intro h x y hxy
    let i : Fin m := ⟨x+y,hxy⟩
    let j : Fin (i.val+1) := ⟨x,by dsimp [i];omega⟩
    have hj : j.rev.val = y := Nat.add_left_cancel (rev_total j : x + _ = x+y)
    rw [← hj]
    exact congrFun (congrFun h i) j
  · intro h
    funext i j
    exact h _ _ (by rw [rev_total];exact i.isLt)

abbrev classMap := (Ideal.Quotient.mkₐ K (markedIdeal p ^ m)).toLinearMap

theorem classMap_kernel : ker (classMap p m) = ker (readJet p m) := by
  rw [read_kernel]
  ext f
  rw [mem_ker]
  exact Ideal.Quotient.eq_zero_iff_mem

def quotientJet : (R K ⧸ (markedIdeal p ^ m)) ≃ₗ[K] Lower K m :=
  ((classMap p m).quotKerEquivOfSurjective
      (Ideal.Quotient.mkₐ_surjective K _)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (classMap_kernel p m)).trans
      ((readJet p m).quotKerEquivOfSurjective (read_surj p m)))

theorem quotientJet_mk (f : R K) :
    quotientJet p m (Ideal.Quotient.mk _ f) = readJet p m f := by
  let e := (classMap p m).quotKerEquivOfSurjective (Ideal.Quotient.mkₐ_surjective K _)
  have h : e.symm (Ideal.Quotient.mk _ f) = Submodule.Quotient.mk f :=
    e.symm_apply_eq.mpr rfl
  rw [quotientJet,LinearEquiv.trans_apply]
  rw [h]
  rfl

theorem quotient_length :
    finrank K (R K ⧸ (markedIdeal p ^ m)) = tri m :=
  (quotientJet p m).finrank_eq.trans (lower_dimension K m)

variable (n : ι → ℕ) (q : ι → K × K) (D : ℕ)

abbrev LocalValues := ∀ i, R K ⧸ (markedIdeal (q i) ^ n i)

def localJet : LocalValues n q ≃ₗ[K] Targets K n :=
  LinearEquiv.piCongrRight fun i => quotientJet (q i) (n i)

def restrict : restrictTotalDegree (Fin 2) K D →ₗ[K] LocalValues n q :=
  LinearMap.pi fun i => (classMap (q i) (n i)).comp (restrictTotalDegree (Fin 2) K D).subtype

theorem restriction_apply (f : restrictTotalDegree (Fin 2) K D) (i : ι) :
    restrict n q D f i = Ideal.Quotient.mk _ f.val := rfl

theorem restriction_jet (c : Lower K (D+1)) :
    localJet n q (restrict n q D (bounded K D c)) = atSites n q (D+1) c := by
  funext i
  change quotientJet (q i) (n i) (Ideal.Quotient.mk _ (polynomial K (D+1) c)) = _
  rw [quotientJet_mk,read_polynomial]
  rfl

theorem restriction_square :
    (localJet n q).toLinearMap.comp ((restrict n q D).comp (bounded K D).toLinearMap) =
      atSites n q (D+1) :=
  LinearMap.ext (restriction_jet n q D)

theorem range_eq :
    (range (restrict n q D)).map (localJet n q).toLinearMap = range (atSites n q (D+1)) := by
  ext v
  constructor
  · rintro ⟨_,⟨f,rfl⟩,rfl⟩
    obtain ⟨c,rfl⟩ := (bounded K D).surjective f
    exact ⟨c,(restriction_jet n q D c).symm⟩
  · rintro ⟨c,rfl⟩
    exact ⟨_,⟨bounded K D c,rfl⟩,restriction_jet n q D c⟩

def obstructionEquiv :
    (LocalValues n q ⧸ range (restrict n q D)) ≃ₗ[K] bubbleCokernel n q D :=
  Submodule.Quotient.equiv _ _ (localJet n q) (range_eq n q D)

theorem obstructionEquiv_mk (z : LocalValues n q) :
    obstructionEquiv n q D (Submodule.Quotient.mk z) = Submodule.Quotient.mk (localJet n q z) := rfl

theorem restrict_bijective_iff :
    Function.Bijective (restrict n q D) ↔ Function.Bijective (atSites n q (D+1)) := by
  have he : atSites n q (D+1) = (localJet n q) ∘ (restrict n q D) ∘ bounded K D :=
    funext fun c => (restriction_jet n q D c).symm
  constructor
  · intro h
    rw [he]
    exact (localJet n q).bijective.comp (h.comp (bounded K D).bijective)
  · intro h
    have hr : ⇑(restrict n q D) =
        (localJet n q).symm ∘ (atSites n q (D+1)) ∘ (bounded K D).symm := by
      funext f
      simp [he]
    rw [hr]
    exact (localJet n q).symm.bijective.comp (h.comp (bounded K D).symm.bijective)

end
end EPI.PolynomialJet
