import BiranIIActualOriginalMarkedTotalTransformChi
import BiranIIActualNativeNefEffectiveUnitPairPrime
import BiranIIActualNativeNefIsotropicDegreeOnePrimeHZero

/-! Paper II, Proposition 4.5, negative-canonical rational ray. On the literal marked plane
tower, primitive orders and isotropic nef F=D(d;m), with Σm<3d, give KF=-2, h⁰(tF)=χ(tF)=t+1 and
the previous degree tF-H empty. The genuine degree-one prime is obtained by RR on A=D(jd;jm-c)
where Σmc=1, rather than assuming a fibration. The upper dimension then comes from restriction
to the actual reduced prime. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open EPI.Incidence.Coble.GeometricNef
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_original_primitive_nef_isotropic_sections
    {k : Type u} [Field k] {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {n : ℕ}
    {T : OriginalMarkedPlaneTower k X π n}
    {H : LineBundleClass X} {E : Fin n → LineBundleClass X}
    (hRoster : OriginalMarkedTotalTransformRoster k T H E)
    (d : ℤ) (m c : Fin n → ℤ) (hd : 0 < d)
    (hIso : d*d = ∑ i, m i*m i)
    (hBez : (∑ i, m i*c i) = 1)
    (hSmall : (∑ i, m i) < 3*d)
    :
    let _ : X.Over (Spec (.of k)) := ⟨π⟩
    ∃ (hInt : IsIntegral X) (hNoeth : AlgebraicGeometry.IsNoetherian X)
      (hProj : X.IsProjectiveOver k)
      (hFact : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)),
      let _ : IsIntegral X := hInt
      let _ : AlgebraicGeometry.IsNoetherian X := hNoeth
      let _ : X.IsProjectiveOver k := hProj
      let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
      let D (a : ℤ) (b : Fin n → ℤ) := H^a * ∏ i, E i ^ (-b i)
      (∀ η : CodimensionOnePoint X, 0 ≤ classIntersectionNumber k X (D d m) (primeDivisorClass η)) →
        3*d - (∑ i,m i) = 2 ∧
          ∀ t : ℕ, betti k (D (d*(t : ℤ)) (fun i => m i*(t : ℤ))) 0 = t+1 ∧
            LineBundleClass.eulerCharBelow k (D (d*(t : ℤ)) (fun i => m i*(t : ℤ))) 3 = (t : ℤ)+1 ∧
            betti k (D (d*(t : ℤ)) (fun i => m i*(t : ℤ))) 1 = 0 ∧
            betti k (D (d*(t : ℤ)) (fun i => m i*(t : ℤ))) 2 = 0 ∧
            betti k (D (d*(t : ℤ)-1) (fun i => m i*(t : ℤ))) 0 = 0 := by
  classical
  intro overX
  let _ : X.Over (Spec (.of k)) := overX
  obtain ⟨hBasis,_⟩ := actual_original_marked_total_transform_roster_chi hRoster
  have hGeom := hBasis
  unfold OriginalTotalTransformBasisInput at hGeom
  obtain ⟨hInt,hProper,hSmooth,hProj,_hGen,_hSelf,_hCross,_hDiag,_hOther,hTwo⟩ := hGeom
  let _ : IsIntegral X := hInt
  let _ : IsProper π := hProper
  let _ : SmoothOfRelativeDimension 2 π := hSmooth
  let _ : Smooth π := SmoothOfRelativeDimension.smooth 2 π
  let _ : X.IsProjectiveOver k := hProj
  have hNoeth : AlgebraicGeometry.IsNoetherian X :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian π
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace π }
  let _ : AlgebraicGeometry.IsNoetherian X := hNoeth
  have hFact (x : X) : UniqueFactorizationMonoid (X.presheaf.stalk x) := by
    let _ := isRegularLocalRing_stalk_of_smooth π x
    infer_instance
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
  have hdim : topologicalKrullDim X ≤ 2 :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension π (n := 2)).le
  let D (a : ℤ) (b : Fin n → ℤ) : LineBundleClass X := H^a * ∏ i,E i ^ (-b i)
  refine ⟨hInt,hNoeth,hProj,hFact,?_⟩
  change (∀ η : CodimensionOnePoint X, 0 ≤ classIntersectionNumber k X (D d m) (primeDivisorClass η)) →
    3*d - (∑ i,m i) = 2 ∧
      ∀ t : ℕ, betti k (D (d*(t : ℤ)) (fun i => m i*(t : ℤ))) 0 = t+1 ∧
        LineBundleClass.eulerCharBelow k (D (d*(t : ℤ)) (fun i => m i*(t : ℤ))) 3 = (t : ℤ)+1 ∧
        betti k (D (d*(t : ℤ)) (fun i => m i*(t : ℤ))) 1 = 0 ∧
        betti k (D (d*(t : ℤ)) (fun i => m i*(t : ℤ))) 2 = 0 ∧
        betti k (D (d*(t : ℤ)-1) (fun i => m i*(t : ℤ))) 0 = 0
  intro hN
  let F := D d m
  let χ (L : LineBundleClass X) := LineBundleClass.eulerCharBelow k L 3
  let τ := 3*d-∑ i,m i
  have hτ : 0 < τ := by dsimp [τ]; omega
  have hN' : ∀ η : CodimensionOnePoint X, 0 ≤ classIntersectionNumber k X F (primeDivisorClass η) := hN
  obtain ⟨_hBij,hPair,_hRR⟩ := actual_original_total_transform_pairing_rr π H E hBasis
  have hPair' (a b : ℤ) (v w : Fin n → ℤ) :
      classIntersectionNumber k X (D a v) (D b w) = a*b - ∑ i,v i*w i :=
    hPair a b v w
  have hFF : classIntersectionNumber k X F F = 0 := by
    change classIntersectionNumber k X (D d m) (D d m) = 0
    rw [hPair',hIso,sub_self]
  have hRR (a : ℤ) (v : Fin n → ℤ) :
      2*χ (D a v) = a*a+3*a+2-∑ i,v i*(v i+1) :=
    actual_original_marked_total_transform_rr_explicit hRoster a v
  have hH2 (a : ℤ) (ha : -2 ≤ a) (v : Fin n → ℤ) : betti k (D a v) 2 = 0 := by
    obtain ⟨L,hL⟩ := mk_surjective (D a v)
    have hL' : mk L = H^a * ∏ i,E i ^ (-v i) := hL
    let _ : Subsingleton (Cohomology L.obj 2) := hTwo a ha v L hL'
    rw [← hL,betti_mk]
    exact Module.finrank_zero_of_subsingleton
  have hLower (a : ℤ) (ha : -2 ≤ a) (v : Fin n → ℤ) :
      χ (D a v) ≤ (betti k (D a v) 0 : ℤ) := by
    have h := surface_euler k (D a v)
    change χ (D a v) = (betti k (D a v) 0 : ℤ) -
      betti k (D a v) 1 + betti k (D a v) 2 at h
    rw [hH2 a ha v] at h
    omega
  have hSumT (q : ℤ) :
      (∑ i,(m i*q)*(m i*q+1)) = (∑ i,m i*m i)*(q*q)+(∑ i,m i)*q := by
    calc
      _ = ∑ i, ((m i*m i)*(q*q)+m i*q) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by simp only [Finset.sum_add_distrib,← Finset.sum_mul]
  have hRRt (q : ℤ) : 2*χ (D (d*q) (fun i => m i*q)) = 2+q*τ := by
    rw [hRR,hSumT,← hIso]
    dsimp only [τ]
    ring
  have hτTwo : 2 ≤ τ := by
    have h := hRRt 1
    omega
  let B₀ : ℤ := ∑ i,c i*(c i-1)
  let j : ℤ := |B₀|+1
  let v (i : Fin n) := m i*j-c i
  let A := D (d*j) v
  have hj : 0 < j := by dsimp only [j]; linarith [abs_nonneg B₀]
  have hdj : -2 ≤ d*j := by
    have h := mul_nonneg hd.le hj.le
    omega
  have hSumA :
      (∑ i,v i*(v i+1)) =
        (∑ i,m i*m i)*(j*j)-(∑ i,m i*c i)*(2*j)+(∑ i,m i)*j+B₀ := by
    calc
      _ = ∑ i, ((m i*m i)*(j*j)-(m i*c i)*(2*j)+m i*j+c i*(c i-1)) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [v]
        ring
      _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,B₀]
  have hAχ : 2*χ A = 2+j*(2+τ)-B₀ := by
    change 2*χ (D (d*j) v) = _
    rw [hRR,hSumA,hBez,← hIso]
    dsimp only [τ]
    ring
  have hApositive : 0 < χ A := by
    have hb := le_abs_self B₀
    have hprod := mul_nonneg hj.le hτ.le
    have hJ : j = |B₀|+1 := rfl
    nlinarith only [hAχ,hb,hprod,hJ,hj]
  have hAlo : χ A ≤ (betti k A 0 : ℤ) := hLower (d*j) hdj v
  have hAsec : 0 < betti k A 0 := by omega
  have hCrossA : (∑ i,m i*v i) = (∑ i,m i*m i)*j-∑ i,m i*c i := by
    calc
      _ = ∑ i, ((m i*m i)*j-m i*c i) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [v]
        ring
      _ = _ := by simp only [Finset.sum_sub_distrib,← Finset.sum_mul]
  have hFA : classIntersectionNumber k X F A = 1 := by
    change classIntersectionNumber k X (D d m) (D (d*j) v) = 1
    rw [hPair',hCrossA,← hIso,hBez]
    ring
  obtain ⟨η,hη⟩ := actual_native_nef_effective_unit_pair_prime k hdim F A hN' hAsec hFA
  have hFp (q : ℤ) : F^q = D (d*q) (fun i => m i*q) := by
    change (H^d * (∏ i, E i ^ (-m i)))^q = H^(d*q) * ∏ i, E i ^ (-(m i*q))
    rw [mul_zpow,← Finset.prod_zpow]
    simp only [← zpow_mul,neg_mul]
  have hUpper (t : ℕ) : betti k (D (d*(t : ℤ)) (fun i => m i*(t : ℤ))) 0 ≤ t+1 := by
    rw [← hFp (t : ℤ)]
    exact actual_native_nef_isotropic_degree_one_prime_hZero_bound k hdim F hN' hFF η hη t
  have hτEq : τ = 2 := by
    have h1 := hRRt (1 : ℤ)
    have h2 := hLower (d*(1 : ℤ)) (by omega) (fun i => m i*(1 : ℤ))
    have h3 : betti k (D (d*(1 : ℤ)) (fun i => m i*(1 : ℤ))) 0 ≤ 1+1 := hUpper 1
    omega
  refine ⟨hτEq,?_⟩
  intro t
  let L := D (d*(t : ℤ)) (fun i => m i*(t : ℤ))
  have hDeg : -2 ≤ d*(t : ℤ) :=
    (show (-2 : ℤ) ≤ 0 by decide).trans (mul_nonneg hd.le (by positivity))
  have hLχ : χ L = (t : ℤ)+1 := by
    have h := hRRt (t : ℤ)
    rw [hτEq] at h
    change 2*χ L = 2+(t : ℤ)*2 at h
    omega
  have hLo : χ L ≤ (betti k L 0 : ℤ) := hLower (d*(t : ℤ)) hDeg (fun i => m i*(t : ℤ))
  have hUp : betti k L 0 ≤ t+1 := hUpper t
  have hLZero : betti k L 0 = t+1 := by omega
  have hLTwo : betti k L 2 = 0 := hH2 (d*(t : ℤ)) hDeg (fun i => m i*(t : ℤ))
  have hLOne : betti k L 1 = 0 := by
    have h := surface_euler k L
    change χ L = (betti k L 0 : ℤ)-betti k L 1+betti k L 2 at h
    rw [hLχ,hLZero,hLTwo] at h
    omega
  refine ⟨hLZero,hLχ,hLOne,hLTwo,?_⟩
  have hPrev : classIntersectionNumber k X F (D (d*(t : ℤ)-1) (fun i => m i*(t : ℤ))) < 0 := by
    change classIntersectionNumber k X (D d m) (D (d*(t : ℤ)-1) (fun i => m i*(t : ℤ))) < 0
    rw [hPair']
    have hSum : (∑ i,m i*(m i*(t : ℤ))) = (∑ i,m i*m i)*(t : ℤ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hSum,← hIso]
    have hEq : d*(d*(t : ℤ)-1)-(d*d)*(t : ℤ) = -d := by ring
    rw [hEq]
    omega
  exact actual_native_integral_nef_negative_hZero k hdim F _ hN' hPrev

end
end BiranII.JointOrdinary
