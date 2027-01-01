import BiranIINativeAttachingBinaryHomogeneousSplit

/-! Actual two-chart section decomposition on D(X₀ X₁) of the original
attaching projective line, using true homogeneous twisting-sheaf
fractions and actual restriction maps. -/
namespace BiranII.NativeAttachingBinaryOverlapSum
open AlgebraicGeometry CategoryTheory MvPolynomial Opposite
open BiranII.NativeAttachingBinaryProjectiveFractions
open BiranII.NativeAttachingBinaryProjectiveForms BiranII.NativeAttachingBinaryHomogeneousSplit
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_attaching_binary_product_open_sum
    (k : Type u) [Field k] (n : ℕ) :
    let U := baseOpen k firstAttachingLabel
    let V := baseOpen k secondAttachingLabel
    let W := Proj.basicOpen (attachingGrading k)
      ((X firstAttachingLabel : MvPolynomial AttachingLabels k) * X secondAttachingLabel)
    let O := Proj.twistingSheaf (attachingGrading k) (n:ℤ)
    let hW : W ≤ U ⊓ V :=
      (Proj.basicOpen_mul (attachingGrading k) (X firstAttachingLabel) (X secondAttachingLabel)).le
    ∀ s : Γ(O,W), ∃ p : Γ(O,U), ∃ q : Γ(O,V),
      s = O.presheaf.map (homOfLE (hW.trans inf_le_left)).op p +
        O.presheaf.map (homOfLE (hW.trans inf_le_right)).op q := by
  intro U V W O hW s
  let x₀ : MvPolynomial AttachingLabels k := X firstAttachingLabel
  let x₁ : MvPolynomial AttachingLabels k := X secondAttachingLabel
  have hP : x₀*x₁ ∈ attachingGrading k 2 :=
    SetLike.mul_mem_graded (baseCoord_degree k firstAttachingLabel) (baseCoord_degree k secondAttachingLabel)
  obtain ⟨a,b,hab,F,hF,hs⟩ := Proj.twistingSheaf.exists_eq_const_basicOpen hP (by decide : 0 < 2) s
  have hb : b = 2*a+n := by omega
  subst b
  obtain ⟨p,q,hpq⟩ := actual_attaching_homogeneous_two_denominator_split k a n ⟨F,hF⟩
  have hA : ((a+n:ℕ):ℤ) = (a*1:ℕ) + (n:ℤ) := by omega
  let pU := actualFraction k firstAttachingLabel hA p
  let qV := actualFraction k secondAttachingLabel hA q
  have hD : (x₀*x₁)^a ∈ attachingGrading k (a*2) := by
    simpa [mul_comm] using SetLike.pow_mem_graded a hP
  have hW' : W ≤ Proj.basicOpen (attachingGrading k) ((x₀*x₁)^a) :=
    fun x hx hx' => hx (x.isPrime.mem_of_pow_mem a hx')
  have hp : x₁^a*p.val ∈ attachingGrading k (2*a+n) := by
    have h := SetLike.mul_mem_graded (baseCoord_pow_degree k secondAttachingLabel a) p.property
    simpa only [Nat.mul_one,show a+(a+n)=2*a+n by omega] using h
  have hq : x₀^a*q.val ∈ attachingGrading k (2*a+n) := by
    have h := SetLike.mul_mem_graded (baseCoord_pow_degree k firstAttachingLabel a) q.property
    simpa only [Nat.mul_one,show a+(a+n)=2*a+n by omega] using h
  have hI := HomogeneousIdeal.mem_irrelevant_of_mem (attachingGrading k) two_pos hP
  have hpW : O.presheaf.map (homOfLE (hW.trans inf_le_left)).op pU =
      Proj.twistingSheaf.const hab (x₁^a*p.val) ((x₀*x₁)^a) hp hD W hW' := by
    dsimp only [pU]
    rw [actualFraction,Proj.twistingSheaf.res_const,Proj.twistingSheaf.const_eq_const_iff hI]
    refine ⟨0,?_⟩
    rw [pow_zero,one_mul,mul_pow]
    exact sub_eq_zero.mpr (by ac_rfl)
  have hqW : O.presheaf.map (homOfLE (hW.trans inf_le_right)).op qV =
      Proj.twistingSheaf.const hab (x₀^a*q.val) ((x₀*x₁)^a) hq hD W hW' := by
    dsimp only [qV]
    rw [actualFraction,Proj.twistingSheaf.res_const,Proj.twistingSheaf.const_eq_const_iff hI]
    refine ⟨0,?_⟩
    rw [pow_zero,one_mul,mul_pow]
    have hmul : (x₀^a*x₁^a)*q.val = x₁^a*(x₀^a*q.val) := by ac_rfl
    exact sub_eq_zero.mpr hmul
  refine ⟨pU,qV,?_⟩
  have hFpq : F = x₁^a*p.val+x₀^a*q.val := hpq
  have hsW : s = Proj.twistingSheaf.const hab F ((x₀*x₁)^a) hF hD W hW' := hs
  have hfrac : Proj.twistingSheaf.const hab F ((x₀*x₁)^a) hF hD W hW' =
      Proj.twistingSheaf.const hab (x₁^a*p.val+x₀^a*q.val) ((x₀*x₁)^a)
        (add_mem hp hq) hD W hW' :=
    Proj.twistingSheaf.const_ext
      (congrArg (fun t : MvPolynomial AttachingLabels k => ((x₀*x₁)^a)*t) hFpq)
  calc
    s = Proj.twistingSheaf.const hab F ((x₀*x₁)^a) hF hD W hW' := hsW
    _ = Proj.twistingSheaf.const hab (x₁^a*p.val+x₀^a*q.val) ((x₀*x₁)^a)
          (add_mem hp hq) hD W hW' := hfrac
    _ = Proj.twistingSheaf.const hab (x₁^a*p.val) ((x₀*x₁)^a) hp hD W hW' +
        Proj.twistingSheaf.const hab (x₀^a*q.val) ((x₀*x₁)^a) hq hD W hW' :=
      (Proj.twistingSheaf.const_add hab (x₁^a*p.val) (x₀^a*q.val) ((x₀*x₁)^a)
        hp hq hD hW').symm
    _ = _ := congrArg₂ (fun a b : Γ(O,W) => a+b) hpW.symm hqW.symm

end
end BiranII.NativeAttachingBinaryOverlapSum
