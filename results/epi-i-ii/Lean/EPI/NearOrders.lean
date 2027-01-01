import EPI.NearLength

/-! The four valuations of a nonzero polynomial. The directional entries in
v count the total order after pullback, before subtracting the ordinary order. -/
namespace EPI.Adjoint.Near
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria EPI.PlaneLine
variable {K : Type*} [Field K] {a b c d x : K × K} {f g l : R K} {n m j : ℕ}

variable (o : Cluster K)
variable (p : K × K) (w : Orders)
variable (v : Orders)

def Values (f : R K) : Prop := Exact 0 v.l (shift p f) ∧
  Exact (A o) v.p (shift p f) ∧ Exact (B o) v.q (shift p f) ∧ Exact (D o) v.r (shift p f)

def Feasible (w v : Orders) : Prop := w.l ≤ v.l ∧ w.l + w.p ≤ v.p ∧
  w.l + w.q ≤ v.q ∧ w.l + w.r ≤ v.r

def Compatible (v : Orders) := v.l ≤ v.p ∧ v.l ≤ v.q ∧ v.l ≤ v.r

theorem values_exist (h : f ≠ 0) : ∃ v, Values o p v f := by
  have z : shift p f ≠ 0 := fun e => h ((shift p).injective (e.trans (map_zero _).symm))
  obtain ⟨i,a⟩ := order_exists (Or.inl (rfl : (0 : R K) = 0)) z
  obtain ⟨j,b⟩ := order_exists (Or.inr (primeA o)) z
  obtain ⟨k,c⟩ := order_exists (Or.inr (primeB o)) z
  obtain ⟨l,d⟩ := order_exists (Or.inr (primeD o)) z
  exact ⟨⟨i,j,k,l⟩,a,b,c,d⟩

theorem feasible (h : Values o p v f) : f ∈ node o p w ↔ Feasible w v := by
  obtain ⟨x,y,z,t⟩ := h
  rw [Feasible,mem_node,x.iff,y.iff,z.iff,t.iff]

theorem compatible (h : Values o p v f) : Compatible v := by
  obtain ⟨x,y,z,t⟩ := h
  exact ⟨y.iff.mp (x.1.higher _),z.iff.mp (x.1.higher _),t.iff.mp (x.1.higher _)⟩

theorem product_mem (h : f ∈ node o p w) (e : g ∈ node o p v) :
    f*g ∈ node o p (combine w v) := by
  obtain ⟨i,j,k,l⟩ := (mem_node ..).mp h
  obtain ⟨r,s,t,u⟩ := (mem_node ..).mp e
  rw [mem_node,map_mul]
  simp only [combine]
  exact ⟨i.mul r,(j.mul s).mono (by omega),(k.mul t).mono (by omega),(l.mul u).mono (by omega)⟩

end
end EPI.Adjoint.Near
