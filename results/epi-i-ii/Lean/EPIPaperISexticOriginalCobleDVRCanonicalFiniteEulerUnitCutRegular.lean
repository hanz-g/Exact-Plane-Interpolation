import EPIPaperISexticOriginalCobleDVRCanonicalNativeGammaResidual
import EPIPaperISexticOriginalCobleDVRSecondSelectedNativeDomain

/-! The same actual second centre remains a native regular pair on
the canonical Euler unit cut. The proof clears denominators in the
actual moving chart; it does not assume flat specialization of a
nonflat closed inclusion. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj BiranII EPIOneMarkedRees HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

private theorem regular_mod_singleton_in_away {A : Type u} [CommRing A] [IsDomain A]
    (f a g : A) (hf : f ≠ 0)
    (h : ∀ z : A, g*z ∈ Ideal.span (Set.singleton a) → z ∈ Ideal.span (Set.singleton a)) :
    let B := Localization.Away f
    let l := algebraMap A B
    ∀ z : B, l g*z ∈ Ideal.span (Set.singleton (l a)) → z ∈ Ideal.span (Set.singleton (l a)) := by
  let B := Localization.Away f
  let l : A →+* B := algebraMap A B
  let I := Ideal.span (Set.singleton (l a))
  let hU : IsUnit (l f) := IsLocalization.Away.algebraMap_isUnit (S := B) f
  have hl : Function.Injective l :=
    IsLocalization.injective (S := B) (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  change ∀ z : B, l g*z ∈ I → z ∈ I
  intro z hz
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp hz
  obtain ⟨m,p,hp⟩ := IsLocalization.Away.surj (S := B) f z
  obtain ⟨n,q,hq⟩ := IsLocalization.Away.surj (S := B) f w
  have hl₀ : l (g*(p*f^n)) = (l g*z)*(l f)^(m+n) := by
    calc
      _ = l g*(l p*(l f)^n) := by simp only [map_mul,map_pow]
      _ = _ := by rw [← hp,pow_add]; ring
  have hl₁ : l (a*(q*f^m)) = (l a*w)*(l f)^(m+n) := by
    calc
      _ = l a*(l q*(l f)^m) := by simp only [map_mul,map_pow]
      _ = _ := by rw [← hq,pow_add]; ring
  have hEq : g*(p*f^n)=a*(q*f^m) :=
    hl (hl₀.trans ((congrArg (fun x : B => x*(l f)^(m+n)) hw).trans hl₁.symm))
  have hm : p*f^n ∈ Ideal.span (Set.singleton a) :=
    h (p*f^n) (Ideal.mem_span_singleton.mpr ⟨q*f^m,hEq⟩)
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hm
  have hs : l (p*f^n) ∈ I := Ideal.mem_span_singleton.mpr
    ⟨l b,(congrArg l hb).trans (map_mul l a b)⟩
  have hVal : l (p*f^n) = (l f)^(m+n)*z := by
    calc
      _ = l p*(l f)^n := by simp only [map_mul,map_pow]
      _ = _ := by rw [← hp,pow_add]; ring
  exact (I.unit_mul_mem_iff_mem (hU.pow (m+n))).mp
    ((congrArg (fun x : B => x ∈ I) hVal).mp hs)

private theorem regular_mod_singleton_after_shear {B : Type u} [CommRing B]
    (a g x y : B) (hx : IsUnit x)
    (h : ∀ z : B, g*z ∈ Ideal.span (Set.singleton a) → z ∈ Ideal.span (Set.singleton a)) :
    ∀ z : B, (x*g+y*a)*z ∈ Ideal.span (Set.singleton a) → z ∈ Ideal.span (Set.singleton a) := by
  intro z hz
  let I := Ideal.span (Set.singleton a)
  have ha : a ∈ I := Ideal.mem_span_singleton_self a
  have hy : (y*a)*z ∈ I := (congrArg (fun v : B => v∈I) (mul_comm z (y*a))).mp
    (I.mul_mem_left z (I.mul_mem_left y ha))
  have hd := I.sub_mem hz hy
  have e : (x*g+y*a)*z-(y*a)*z = x*(g*z) := by ring
  exact h z ((I.unit_mul_mem_iff_mem hx).mp ((congrArg (fun v : B => v∈I) e).mp hd))

private theorem regular_mod_singleton_flip {B : Type u} [CommRing B] [IsDomain B]
    (a g : B) (ha : a ≠ 0)
    (h : ∀ z : B, g*z ∈ Ideal.span (Set.singleton a) → z ∈ Ideal.span (Set.singleton a)) :
    ∀ z : B, a*z ∈ Ideal.span (Set.singleton g) → z ∈ Ideal.span (Set.singleton g) := by
  intro z hz
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp hz
  have hw' : g*w ∈ Ideal.span (Set.singleton a) := Ideal.mem_span_singleton.mpr ⟨z,hw.symm⟩
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp (h w hw')
  have e : a*z = a*(g*v) := hw.trans ((congrArg (fun t : B => g*t) hv).trans (by ring))
  exact Ideal.mem_span_singleton.mpr ⟨v,mul_left_cancel₀ ha e⟩

private theorem localized_euler_pair_order {T : Type u} [CommRing T] [IsDomain T]
    (a g α b y : T) (hF : α*y ≠ 0) (ha₀ : a ≠ 0)
    (hg : ∀ z : T, g*z ∈ Ideal.span (Set.singleton a) → z ∈ Ideal.span (Set.singleton a)) :
    let S := Localization.Away (α*y)
    let l : T →+* S := algebraMap T S
    let a' := l a
    let G := l (α*g+b*a)
    let Ginf := (l y)^4*G+(l y)^2*a'
    (∀ z : S, G*z ∈ Ideal.span (Set.singleton a') → z ∈ Ideal.span (Set.singleton a')) ∧
    (∀ z : S, a'*z ∈ Ideal.span (Set.singleton G) → z ∈ Ideal.span (Set.singleton G)) ∧
    (∀ z : S, Ginf*z ∈ Ideal.span (Set.singleton a') → z ∈ Ideal.span (Set.singleton a')) ∧
    (∀ z : S, a'*z ∈ Ideal.span (Set.singleton Ginf) → z ∈ Ideal.span (Set.singleton Ginf)) := by
  let f := α*y
  let S := Localization.Away f
  let l : T →+* S := algebraMap T S
  let a' := l a
  let G := l (α*g+b*a)
  let Ginf := (l y)^4*G+(l y)^2*a'
  let _ : IsDomain S := Localization.Away.isDomain hF
  have ha : a' ≠ 0 := fun e => ha₀
    ((IsLocalization.injective (S := S) (powers_le_nonZeroDivisors_of_noZeroDivisors hF))
      (e.trans (map_zero l).symm))
  have hU : IsUnit (l α*l y) :=
    (congrArg IsUnit (map_mul l α y)).mp (IsLocalization.Away.algebraMap_isUnit (S := S) f)
  have hα := isUnit_of_mul_isUnit_left hU
  have hy := isUnit_of_mul_isUnit_right hU
  have h₀ := regular_mod_singleton_in_away f a g hF hg
  have hG : G = l α*l g+l b*a' :=
    (map_add l _ _).trans (congrArg₂ (fun x z : S => x+z) (map_mul l α g) (map_mul l b a))
  have hL : ∀ z : S, G*z ∈ Ideal.span (Set.singleton a') → z ∈ Ideal.span (Set.singleton a') := by
    rw [hG]
    exact regular_mod_singleton_after_shear a' (l g) (l α) (l b) hα h₀
  have hR : ∀ z : S, Ginf*z ∈ Ideal.span (Set.singleton a') → z ∈ Ideal.span (Set.singleton a') :=
    regular_mod_singleton_after_shear a' G ((l y)^4) ((l y)^2) (hy.pow 4) hL
  exact ⟨hL,regular_mod_singleton_flip a' G ha hL,hR,regular_mod_singleton_flip a' Ginf ha hR⟩

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev J₀ := OriginalCobleOldCoordinateCenter K
private abbrev ρ := MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))
private abbrev d (t : actualReesIndex (J K v)) := originalCobleDVRSelectedReesDenominator K v t 1
private abbrev B (t : actualReesIndex (J K v)) := Away (reesAlgebra.grade (J K v)) (d K v t)
private abbrev τ (t : actualReesIndex (J K v)) :=
  originalCobleDVRReesAwayCoeff K v (d K v t) (MvPolynomial.C (PowerSeries.X : PowerSeries K))

theorem originalCobleDVRCanonicalFiniteEulerUnitCut_regular
    (s : actualReesIndex (J₀ K)) (t : actualReesIndex (J K v)) (ht : (ρ K) t.val=s.val)
    (hn : originalCobleAffineNormalizationFromPlane K s.val ≠ 0)
    (hp : (J₀ K).map (originalCobleAffineNormalizationFromPlane K) =
      Ideal.span (Set.singleton (originalCobleAffineNormalizationFromPlane K s.val)))
    (g α b y : B K v t)
    (hg : ∀ z : B K v t, g*z ∈ Ideal.span (Set.singleton (τ K v t)) →
      z ∈ Ideal.span (Set.singleton (τ K v t)))
    (hf : IsUnit (originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp (α*y))) :
    let S := Localization.Away (α*y)
    let l : B K v t →+* S := algebraMap (B K v t) S
    let a := l (τ K v t)
    let G := l (α*g+b*(τ K v t))
    let Ginf := (l y)^4*G+(l y)^2*a
    (∀ z : S, G*z ∈ Ideal.span (Set.singleton a) → z ∈ Ideal.span (Set.singleton a)) ∧
    (∀ z : S, a*z ∈ Ideal.span (Set.singleton G) → z ∈ Ideal.span (Set.singleton G)) ∧
    (∀ z : S, Ginf*z ∈ Ideal.span (Set.singleton a) → z ∈ Ideal.span (Set.singleton a)) ∧
    (∀ z : S, a*z ∈ Ideal.span (Set.singleton Ginf) → z ∈ Ideal.span (Set.singleton Ginf)) := by
  let ψ := originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp
  let η := literalRatPointSource K
  have hF : α*y ≠ 0 := by
    intro he
    have h : η (ψ (α*y)) = 0 :=
      (congrArg (fun z : B K v t => η (ψ z)) he).trans
        ((congrArg η (map_zero ψ)).trans (map_zero η))
    exact not_isUnit_zero ((congrArg IsUnit h).mp (hf.map η))
  obtain ⟨hD,_,hτ⟩ := originalCobleDVRSelectedNativeChart_domain_tau K v t (1 : Plane K) one_ne_zero
  let _ : IsDomain (B K v t) := hD
  exact localized_euler_pair_order (τ K v t) g α b y hF hτ hg

end EPIPaperISexticProj.E0AlgebraicSpecialization
