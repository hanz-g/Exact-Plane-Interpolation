import EPIPaperIMarkedSymbolSpace
import EPIPaperISymbolReadingLinear

/-! Read the whole symbol space in a single plane chart. The
coordinate map is linear and injective before imposing any bound
on the degree or the marked jets. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
universe u v w
variable {K : Type u} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals


attribute [local instance 2100] Field.toCommRing
open MvPolynomial hiding X C constantCoeff
variable {d n j m : ℕ}

open PlaneBlowup
variable {A : Div}

def atPlane (hx : fibre K x ≠ 0) (hq : 0 < q) (u : symbols D b x y q p a c w) :=
  (planeChart hx).read hq (allowed_le _ _ _ _ _ _ _ _ (symbol_witness u).choose_spec.2.1)

theorem atPlane_eq (hx : fibre K x ≠ 0) (hq : 0 < q) {u : symbols D b x y q p a c w}
    (h : g ∈ initialWeightIdeal x (tau K) q w) (e : symbolMap x q w g = u.val) :
    atPlane hx hq u = (planeChart hx).read hq h := by
  have k := (symbol_witness u).choose_spec.2
  have ht : symbolMap x q w ((symbol_witness u).choose - g) = 0 := by
    rw [map_sub,k.2,e,sub_self]
  have t : (symbol_witness u).choose - g ∈ initialWeightIdeal x (tau K) q (w+1) :=
    (Submodule.Quotient.mk_eq_zero _).mp ht
  have eq : classOf (allowed_le _ _ _ _ _ _ _ _ k.1) = classOf h :=
    (Subtype.ext_iff.trans (Submodule.Quotient.eq _)).mpr t
  unfold atPlane WeightChart.read
  exact congrArg (fun z => (planeChart hx).identify ∘
    (planeChart hx).param.coordinates (planeChart hx).nonzero w hq z) eq

def centralRead (hx : fibre K x ≠ 0) (hq : 0 < q) :
    symbols D b x y q p a c w →ₗ[K] (Fin (w/q+1) → Coord (fibre K x)) where
  toFun := atPlane hx hq
  map_add' u v := by
    obtain ⟨f,_,h,r⟩ := symbol_witness u
    obtain ⟨g,_,k,s⟩ := symbol_witness v
    have e : symbolMap x q w (f+g) = (u+v).val := by rw [map_add,r,s]; rfl
    have m := allowed_le _ _ _ _ _ _ _ _ h
    have n := allowed_le _ _ _ _ _ _ _ _ k
    rw [atPlane_eq hx hq (Ideal.add_mem _ m n) e,atPlane_eq hx hq m r,atPlane_eq hx hq n s]
    exact (planeChart hx).read_add hq m n
  map_smul' d u := by
    obtain ⟨f,_,h,r⟩ := symbol_witness u
    have m := allowed_le _ _ _ _ _ _ _ _ h
    let k : coeffRing K := MvPolynomial.C (PowerSeries.C d)
    have e : symbolMap x q w (k*f) = (d • u).val := by
      have t : d • f = k*f := by
        rw [Algebra.smul_def,MvPolynomial.algebraMap_apply,PowerSeries.algebraMap_apply]
        rfl
      rw [← t,map_smul,r]
      rfl
    rw [atPlane_eq hx hq (Ideal.mul_mem_left _ k m) e,atPlane_eq hx hq m r]
    funext j
    have l := WeightChart.read_mul (X:=planeChart hx) hq (Ideal.mul_mem_left _ k m) m
      (d:=k) (show k*f-k*f ∈ initialWeightIdeal x (tau K) q (w+1) by rw [sub_self]; exact Ideal.zero_mem _) j
    have kd : (planeChart hx).red k = algebraMap K (Coord (fibre K x)) d := by
      rw [red_plane,show fibre K k = MvPolynomial.C d from by
        unfold k fibre;rw [MvPolynomial.map_C,PowerSeries.constantCoeff_C]]
      exact (res (fibre K x)).commutes d
    rw [kd] at l
    exact l.trans (Algebra.smul_def d _).symm

theorem centralRead_injective (hx : fibre K x ≠ 0) (hq : 0 < q) :
    Function.Injective (centralRead (D:=D) (b:=b) (y:=y) (p:=p) (a:=a) (c:=c) (w:=w) hx hq) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u e
  obtain ⟨f,_,h,r⟩ := symbol_witness u
  change atPlane hx hq u = 0 at e
  rw [atPlane_eq hx hq (allowed_le _ _ _ _ _ _ _ _ h) r] at e
  apply Subtype.ext
  rw [← r]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (((planeChart hx).read_zero hq (allowed_le _ _ _ _ _ _ _ _ h)).mp e)

end
end EPI.Incidence.Coble.TwoWeights
