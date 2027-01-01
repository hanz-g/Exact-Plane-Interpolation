import EPIPaperICommonSymmetricDegrees

/-! Read the radial equations on a literal smaller affine on the strict transform. Only the given divisibilities on the polynomial chart are used. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal FastCurve EPIOneMarkedRees EPI.PolynomialJet
open EPIShared.ActualAtSitesMatrix BiranII Bridge Smoothing Seam MarkedSlice
open CentralJets PlaneBlowup
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K} {D A : Div}
variable {m : ℕ} {R S : Type u} [CommRing R] [CommRing S]

structure Radial (Y : Actual v A f) (D : Div) (σ : TestRow A → K)
    (φ : Coord f →+* S) (ρ : R →+* S) (c z d : S) : Prop where
  data : ∃ (l : Ten) (i : Fin 2) (t : Bin K) (e : t = chartEq v A f l i)
    (g : Coord t →+* R),
    (∀ x, φ x = ρ (g (trace Y l i t e x))) ∧
    c = ρ (g (res t (MvPolynomial.X 0 ^ ordersOf A l))) ∧
    z = ρ (g (res t (correction σ l i))) ∧
    d = ρ (g (res t (MvPolynomial.X 0 ^ ordersOf D l)))

theorem radial_shift {Y : Actual v A f} {σ : TestRow A → K}
    {φ : Coord f →+* S} {ρ : R →+* S} {c z d : S}
    (h : Radial Y D σ φ ρ c z d) {x : Fin (m+1) → Coord f}
    (r : x ∈ charts Y D σ m) :
    ∃ w : Fin (m+1) → R, shift c z (φ ∘ x) = d • (ρ ∘ w) := by
  obtain ⟨l,i,t,e,g,b,rfl,rfl,rfl⟩ := h.data
  subst t
  let F := trace Y l i _ rfl
  let T := chartEq v A f l i
  let a := res T (MvPolynomial.X 0 ^ ordersOf A l)
  let k := res T (correction σ l i)
  let n := res T (MvPolynomial.X 0 ^ ordersOf D l)
  have hk : ∀ j, n ∣ shift a k (F ∘ x) j := by
    intro j
    simp only [charts,Submodule.mem_iInf] at r
    have u := r l i
    exact Ideal.mem_span_singleton.mp (show shift a k (F ∘ x) j ∈ Ideal.span {n} from u j)
  choose w r using hk
  refine ⟨g ∘ w,?_⟩
  exact radial φ (ρ.comp g) a k n x w F.toRingHom b r

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
