import EPIPaperIScalarOriginEleven
import EPIPaperIScalarFixedToLow
import EPIPaperIScalarPlaneCriterion
import EPIPaperIScalarLowComparison
import EPIPaperICommonEffectiveShift093
import EPIPaperIScalarLowSuffices

/-! I, §10.1. A quartic divided by a pencil supplies the two degree-two systems. Together with the multiplication argument this covers every positive trace shift. -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {m : ℕ} {M L P : InvertibleSheaf X}
    {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData} (c : LineAtlas K I P M L)
attribute [local instance] openAlgebra

variable {U : X.Opens} {T : X.Modules}

open EPI.Elliptic.ProductTest EPI.Elliptic.TateLine
open scoped Pointwise
variable {i j x d N : ℕ} {S : Type*} [Field S] [Algebra K S]
open EPI.Elliptic.MarkedChart
variable {H J : InvertibleSheaf X}
variable {F : Type*} [NormedField F] [CompleteSpace F] [CharZero F] [IsUltrametricDist F]
    [Algebra F S] {q p A B : Fˣ} {G R : LineBundleClass X} (u : FrameUnits S)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk)

section
/-! The two residual pencils in the one exceptional small degree, by division of a quartic system. -/
variable {c u} (hq : ‖(q:F)‖ < 1)
variable [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [ConnectedSpace X] (r : c.HasRankAtEleven u)

theorem cancel_third_quadratic {C : Type*} [CommGroup C] (m v w : C)
    (j : ℕ) (k : j ≤ 1) :
    m^2/(w*v^0) * (v^(2-j)*m^j*w) = m^(4-(2-j))*v^(2-j) := by
  rw [pow_zero,mul_one,show 4-(2-j) = 2+j by omega,pow_add,
    mul_comm (v^(2-j)*m^j),← mul_assoc,div_mul_cancel]
  ac_rfl

include hq r in
theorem LineAtlas.OriginNet.second (f : c.OriginNet u 0 q p (normalFactor A p 2))
    (j : ℕ) (k : j ≤ 1) :
    c.ClassImage u q p (LineBundleClass.mk (scalarLine P M L 2 j)) (A⁻¹*p^j) 2 := by
  have m := f.origin.four hq r f.net
  have w := f.origin.swap hq r f.mark m (by decide) (by decide) (2-j) (by omega)
  apply f.third.remove_at hq r w (by decide) (by decide)
  · rw [scalar_class]
    exact cancel_third_quadratic _ _ _ j k
  · have t := cancel_third_quadratic (-1:Fˣ) (-p⁻¹) (normalFactor A p 2) j k
    rw [pencil_label p j k,pow_zero,mul_one,
      mul_comm ((-p⁻¹)^2 * p^j),← mul_assoc (normalFactor A p 2),normalFactor,
      div_mul_cancel A⁻¹] at t
    exact t
end

section
/-! Shared frame units for the two columns at n = 1. -/
variable {T' : InvertibleSheaf X} (j₀ : ((powerLine P 1).tensorProduct L).obj ≅ T'.obj)

omit [CompleteSpace F] in
/-- With only two rows, arbitrary choices of their units automatically
give a common multiplier and a geometric progression. -/
theorem LineAtlas.two_windows (r : ℕ)
    (φ : PowerSeries S →ₐ[S] PowerSeries S)
    (o : PowerSeries.X ∣ φ PowerSeries.X) (z : φ PowerSeries.X ∣ PowerSeries.X)
    (w : ∀ i ≤ 1, ∃ v : (PowerSeries S)ˣ,
      ProductTest.window S r φ v.val (LinearMap.range (c.powerRead 2 i)) ≤
        slice S r (germs q p (A⁻¹*p^i) 2)) :
    (c.shift j₀).MatchThrough r S q p A 1 2 := by
  let f := φ.toRingHom.comp (PowerSeries.map (algebraMap K S))
  have l : f PowerSeries.X = φ PowerSeries.X := by simp [f]
  obtain ⟨g,a⟩ := w 0 (by decide)
  obtain ⟨v,b⟩ := w 1 (by decide)
  let u := g⁻¹*v
  have m (i : ℕ) (hi : i ≤ 1) :
      ProductTest.window S r φ (g.val * u.val^i) (LinearMap.range (c.powerRead 2 i)) ≤
        slice S r (germs q p (A⁻¹*p^i) 2) := by
    interval_cases i
    · rw [pow_zero,mul_one]
      exact a
    · rw [pow_one,← Units.val_mul,show g*u = v by unfold u;rw [← mul_assoc,mul_inv_cancel,one_mul]]
      exact b
  refine ⟨f,by rw [l];exact o,by rw [l];exact z,g.val,u.val,g.isUnit,u.isUnit,?_⟩
  intro i x
  obtain ⟨t,h⟩ := c.shift_read j₀ i x
  have e := window_member S (r:=r) (c.powerRead 2 i.val) φ (g.val*u.val^i.val) t
  obtain ⟨y,a,k⟩ := m i.val (by omega) e
  refine ⟨y,a,?_⟩
  rw [← h]
  change ProductTest.project S r y =
    ProductTest.project S r (g.val*u.val^i.val * f (c.read (m:=1+1) ⟨i.val,by omega⟩ t)) at k
  rw [mul_assoc,mul_comm (u.val^i.val)] at k
  exact (ProductTest.project_zero _).mp (by rw [_root_.map_sub,k,sub_self])
end

section
/-! Simultaneous quadratic comparison at every finite order. -/
open CurveEuler (HasGenus)
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] [QuasiSeparatedSpace X]
    {s : Copies.SpecOf K ⟶ X}
    (b : s ≫ X ↘ Spec (.of K) = 𝟙 _) (h : HasGenus (X ↘ Spec (.of K)) 1)
    (D : I.IsEffectiveCartier) (a : c.Simple) (hI : D.toInvertibleSheaf.eulerDegree K = -1)
    (hP : P.eulerDegree K = 1) (hM : M.eulerDegree K = 1) (hL : L.eulerDegree K = 0)
    (hq : ‖(q:F)‖ < 1) {T' : InvertibleSheaf X}

include b h a hI hP hM hL hq in
theorem LineAtlas.quadratic_match (j₀ : ((powerLine P 1).tensorProduct L).obj ≅ T'.obj)
    (k : LineBundleClass.mk P * LineBundleClass.mk D.toInvertibleSheaf = 1)
    (v : c.MarkedPlane S 0 q p (normalFactor A p 2)) (r : ℕ) :
    (c.shift j₀).MatchThrough r S q p A 1 2 := by
  obtain ⟨u,f⟩ := LineAtlas.plane_origin b h D a hI hP hM hq k v
  have z := LineAtlas.rank_eleven b h D a hI u
  obtain ⟨s,e⟩ := (LineAtlas.CubicFlags.flex hq z f).choose (J:=powerLine P 3)
    (c.p.powLine 3) (powerLine_class P 3)
  obtain ⟨φ,o,y,g⟩ := c.eleven_lifts u b h D a hI hP hq s e
  apply c.two_windows j₀ r φ o y
  intro i hi
  obtain ⟨t,l⟩ := (f.second hq z i hi).choose (J:=scalarLine P M L 2 i)
    (scalarBasis c.p c.d c.l 2 i) rfl
  have d : (scalarLine P M L 2 i).eulerDegree K = (↑(2:ℕ):ℤ) := by
    have t := scalar_degree (m:=2) (x:=0) hP hM (by simpa using hL) ⟨i,by omega⟩
    exact t.trans (by omega)
  obtain ⟨w,m⟩ := g _ (scalarBasis c.p c.d c.l 2 i) _ _ _ t.isUnit d
    (by decide) (by decide) l
  exact ⟨w,m r⟩
end

section
/-! All positive trace shifts, with the degree-two endpoint. -/
open CurveEuler (HasGenus)
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] [QuasiSeparatedSpace X]
    {s : Copies.SpecOf K ⟶ X}
    (b : s ≫ X ↘ Spec (.of K) = 𝟙 _) (h : HasGenus (X ↘ Spec (.of K)) 1)
    (D : I.IsEffectiveCartier) (a : c.Simple) (hI : D.toInvertibleSheaf.eulerDegree K = -1)
    (hP : P.eulerDegree K = 1) (hM : M.eulerDegree K = 1) (hL : L.eulerDegree K = 0)
    (hq : ‖(q:F)‖ < 1) {T' : InvertibleSheaf X}
variable {t : ℕ}

include b h a hI hP hM hL hq in
theorem LineAtlas.positive_shift (j₀ : ((powerLine P t).tensorProduct L).obj ≅ T'.obj)
    (k : LineBundleClass.mk P * LineBundleClass.mk D.toInvertibleSheaf = 1)
    (v : c.MarkedPlane S 0 q p (normalFactor A p N)) (r : ℕ)
    (hm : 0 < m) (ht : 0 < t) (e : m+t = N) :
    (c.shift j₀).MatchThrough r S q p A m N := by
  subst N
  by_cases h₀ : m+t ≤ 2
  · obtain rfl : m = 1 := by omega
    obtain rfl : t = 1 := by omega
    exact c.quadratic_match b h D a hI hP hM hL hq j₀ k v r
  have g := LineAtlas.plane_eleven b h D a hI hP hM hq k v
  have u : L.eulerDegree K = -((0:ℕ):ℤ) := by simpa using hL
  have f := c.eleven_low b h D a hI hP hM u hq g (r+(m+t)+5)
  have o := c.low_suffices b h D a hI hP hM u hq (by omega) (by omega) f
  rw [zero_add] at o
  obtain ⟨φ,i,z,g₀,r₀,a₀,b₀,w⟩ := c.shift_match (m:=m) j₀ o
  refine ⟨φ,i,z,g₀,r₀,a₀,b₀,fun i s => ?_⟩
  obtain ⟨y,l,p⟩ := w i s
  exact ⟨y,l,(pow_dvd_pow _ (show r ≤ r+(m+t)+5 by omega)).trans p⟩
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
