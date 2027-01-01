import EPI.JetCRT
import EPI.PlaneChart
import EPI.BubbleEquiv

/-! Pass from ordered polynomials on Fin 2 to their values as elements of
the original affine plane ring. The map is an equivalence over an infinite
field. Both the marked ideal and every jet coordinate are preserved. -/
namespace EPI.PolynomialJet
open EPIOneMarkedRees MvPolynomial BiranII Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K ι : Type*} [Field K]

def values (K : Type*) [Field K] : R K →ₐ[K] planeRing K :=
  aeval (Fin.cases (xMinus 0) (fun _ : Fin 1 => yMinus 0))

theorem values_apply (f : R K) (p : K × K) :
    affineEvaluation p (values K f) = eval (markCoordinate p) f := by
  have he : (affineEvaluation p).comp (values K) = aeval (R := K) (markCoordinate p) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,values,aeval_X,aeval_X]
    fin_cases i <;> exact sub_zero _
  rw [← AlgHom.comp_apply,he,aeval_eq_eval]

theorem values_polynomial {d : ℕ} (c : Lower K d) :
    values K (polynomial K d c) = Plane.sections K d c :=
  Subtype.ext (_root_.funext (fun p => (values_apply _ p).trans (polynomial_value c p)))

theorem values_surj : Function.Surjective (values K) := by
  intro a
  obtain ⟨d,c,hc⟩ := (show finitePlane a.val from a.property)
  exact ⟨polynomial K d c,(values_polynomial c).trans (Subtype.ext hc)⟩

theorem values_inj [Infinite K] : Function.Injective (values K) := by
  intro f g h
  apply MvPolynomial.funext
  intro x
  have hx : markCoordinate (x 0,x 1) = x := by
    funext i
    fin_cases i <;> rfl
  rw [← hx,← values_apply,← values_apply,h]

def asFunction (K : Type*) [Field K] [Infinite K] : R K ≃ₐ[K] planeRing K :=
  AlgEquiv.ofBijective (values K) ⟨values_inj,values_surj⟩

def affine (K : Type*) [Field K] : R K →ₗ[K] affineFunctions K where
  toFun f := ⟨(values K f).val,(values K f).property⟩
  map_add' f g := Subtype.ext (congrArg Subtype.val (map_add (values K) f g))
  map_smul' r f := Subtype.ext (congrArg Subtype.val ((values K).toLinearMap.map_smul r f))

theorem affine_polynomial {d : ℕ} (c : Lower K d) :
    affine K (polynomial K d c) = polynomialLift c := Subtype.ext (_root_.funext (fun p => (values_apply _ p).trans (polynomial_value c p)))

theorem affine_bijective [Infinite K] : Function.Bijective (affine K) := by
  refine ⟨fun f g h => values_inj (Subtype.ext (congrArg Subtype.val h)),?_⟩
  rintro ⟨f,d,c,rfl⟩
  exact ⟨_,affine_polynomial c⟩

variable (n : ι → ℕ) (q : ι → K × K) (D : ℕ)

theorem affine_square [Infinite K] (f : R K) :
    affineJets n q (affine K f) = localJet n q (allClasses n q f) := by
  have h : f ∈ range (polynomial K (f.totalDegree+1)) := by
    rw [polynomial_range,mem_restrictTotalDegree]
  obtain ⟨c,hc⟩ := h
  rw [← hc,affine_polynomial,affine_jets_of]
  exact (restriction_jet n q _ c).symm

theorem power_iff [Infinite K] (p : K × K) (m : ℕ) (f : R K) :
    values K f ∈ atPoint (affineEvaluation p) ^ m ↔ f ∈ markedIdeal p ^ m := by
  have h : f ∈ range (polynomial K (f.totalDegree+1)) := by
    rw [polynomial_range,mem_restrictTotalDegree]
  obtain ⟨c,hc⟩ := h
  rw [← hc,values_polynomial,plane_ideal_iff,← jet_iff_ideal,jet_zero_iff]
  rfl

theorem power_image [Infinite K] (p : K × K) (m : ℕ) :
    (markedIdeal p ^ m).map (values K).toRingHom = atPoint (affineEvaluation p) ^ m := by
  have e : markedIdeal p ^ m =
      (atPoint (affineEvaluation p) ^ m).comap (values K).toRingHom :=
    Ideal.ext fun f => (power_iff p m f).symm
  rw [e]
  exact Ideal.map_comap_of_surjective _ values_surj _

theorem infinity_image :
    (restrictTotalDegree (Fin 2) K D).map (affine K) = atInfinity K D := by
  ext f
  rw [← polynomial_range,← LinearMap.range_comp]
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨c,(congrArg Subtype.val (affine_polynomial c)).symm⟩
  · rintro ⟨c,hc⟩
    exact ⟨c,(affine_polynomial c).trans (Subtype.ext hc)⟩

theorem ideal_image [Infinite K] :
    ((intersection n q).restrictScalars K).map (affine K) = affineFat n q := by
  ext f
  obtain ⟨g,rfl⟩ := affine_bijective.2 f
  have e (S : Submodule K (R K)) : affine K g ∈ S.map (affine K) ↔ g ∈ S := by
    constructor
    · rintro ⟨x,hx,h⟩
      exact affine_bijective.1 h ▸ hx
    · exact fun h => ⟨_,h,rfl⟩
  rw [e,affine_fat_iff]
  change g ∈ intersection n q ↔ _
  rw [intersection,Ideal.mem_iInf]
  exact forall_congr' fun i => (power_iff (q i) (n i) g).symm.trans
    (plane_ideal_iff (q i) _ (n i))

end
end EPI.PolynomialJet
