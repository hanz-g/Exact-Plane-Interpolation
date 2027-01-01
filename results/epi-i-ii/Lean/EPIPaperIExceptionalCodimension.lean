import EPIPaperIJointDefect

/-! Paper I, Lemma 3.1 with a bound on exceptions. The intersection
inside the plane sections is taken after restoring the fixed divisor.
The two error terms are dimensions of finite symbol images. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals
open LinearMap
variable {A B : Div}

def putBack (v : Ten → K × K) (T : Div) (f s : R K) (a c : ℕ) :
    sections v T →ₗ[K] R K :=
  (LinearMap.mulLeft K (f^a*s^c)).comp (sections v T).subtype

def jointTests (D T : Div) (v : Ten → K × K) (b : Ten → PowerSeries K × PowerSeries K)
    (x y : coeffRing K) (a c : ℕ) (hq : 0 < q) (hp : 0 < p) :=
  both v T (fibre K x) (fibre K y)
    (topImages D b x y p a c hq) (topImages D b y x q c a hp)

def tested (D T : Div) (v : Ten → K × K) (b : Ten → PowerSeries K × PowerSeries K)
    (x y : coeffRing K) (a c : ℕ) (hq : 0 < q) (hp : 0 < p) :=
  (jointTests D T v b x y a c hq hp).map (putBack v T (fibre K x) (fibre K y) a c)

def deficit (D : Div) (b : Ten → PowerSeries K × PowerSeries K)
    (x y : coeffRing K) (q p a c : ℕ) :=
  finrank K (symbols D b x y q p a c (q*a-1)) +
  finrank K (symbols D b y x p q c a (p*c-1))

theorem obstruction_passes (d : 0 ≤ D.1) (v₀ : reduceMarks constantCoeff b = v)
    (X : Actual v A (fibre K x)) (Y : Actual v B (fibre K y))
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (wf : q*a ≤ w) (ws : p*c ≤ w) (z : approxSpace D b w)
    (h : obstruction D b w x y q p a c z = 0) :
    approxRed D b w z ∈ tested D (D - (a • A + c • B)) v b x y a c hq hp := by
  let C : Crossing (coeffRing K) (R K) := ⟨fibre K,x,y,tau K,parameter K,X.nz,Y.nz,cop⟩
  rw [obstruction_zero _ hq hp ha hc] at h
  change planeColumn K D z.val ∈ C.weight q (q*a) ∧
    planeColumn K D z.val ∈ C.rev.weight p (p*c) at h
  obtain ⟨r,t,l,u,e,_⟩ := C.top hq hp ha hc h.1 h.2
  have hg : fibre K (planeColumn K D z.val) = fibre K x ^ a * fibre K y ^ c * fibre K l := by
    change planeColumn K D z.val = x^a*y^c*l + tau K*u at e
    rw [e,map_add,map_mul,map_mul,map_pow,map_pow,map_mul,(parameter K).vanish,zero_mul,add_zero]
  have sec := residues_le_sections D b w ((mem_residues _).mpr ⟨z.val,z.property,hg⟩)
  rw [v₀] at sec
  have fx := top_mem (p:=p) (x:=x) (y:=y) hq (approximate_test z wf) r hg
  have fy := top_mem (p:=q) (x:=y) (y:=x) (c:=a) (r:=fibre K l) hp
    (approximate_test z ws) t (by rw [hg,mul_comm ((fibre K x)^a)])
  change fibre K (planeColumn K D z.val) ∈ _
  rw [hg]
  exact ⟨⟨_,section_cancel d X Y sec⟩,⟨fx,fy⟩,rfl⟩

theorem exceptions {T : Div} (d : 0 ≤ D.1) (v₀ : reduceMarks constantCoeff b = v)
    (X : Actual v A (fibre K x)) (Y : Actual v B (fibre K y))
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (t : D - (a • A + c • B) = T) (wf : q*a ≤ w) (ws : p*c ≤ w) :
    finrank K (residues D b w) ≤
      finrank K (residues D b w ⊓ tested D T v b x y a c hq hp : Submodule K (R K)) +
      deficit D b x y q p a c := by
  subst T
  let M := tested D (D - (a • A + c • B)) v b x y a c hq hp
  have h := excess X.nz Y.nz cop hq hp ha hc wf ws M
    (obstruction_passes d v₀ X Y cop hq hp ha hc wf ws)
  have k := (M.mkQ.domRestrict (residues D b w)).finrank_range_add_finrank_ker
  rw [range_domRestrict,ker_domRestrict,Submodule.ker_mkQ] at k
  rw [← (Submodule.submoduleOfEquivInf M (residues D b w)).finrank_eq,← k,Nat.add_comm]
  exact Nat.add_le_add_left h _

end
end EPI.Incidence.Coble.TwoWeights
