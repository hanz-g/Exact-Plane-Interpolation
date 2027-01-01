import BiranIISymbols
import BiranIITranslate

/-! A function is polynomial if it is represented by a finite list
    of binary forms. The degrees of the lists need not coincide. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K : Type*} [Field K]

def finitePlane (f : K × K → K) : Prop :=
  ∃ d : ℕ, ∃ c : Lower K d, planeValue c = f

theorem value_zero (d : ℕ) : planeValue (0 : Lower K d) = 0 := by
  funext z
  exact Finset.sum_eq_zero fun i _ => (valueMap K i.val z).map_zero

theorem value_add {d : ℕ} (c b : Lower K d) :
    planeValue (c+b) = planeValue c + planeValue b := by
  funext z
  rw [Pi.add_apply,planeValue,planeValue,planeValue,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (valueMap K i.val z).map_add (c i) (b i)

theorem upgrade_value {d e : ℕ} (h : d ≤ e) (c : Lower K d) :
    ∃ b : Lower K e, planeValue b = planeValue c := by
  induction e, h using Nat.le_induction with
  | base => exact ⟨c,rfl⟩
  | succ e he ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨Fin.snoc (α := fun i : Fin (e+1) => Layer K i.val) b 0,?_⟩
    rw [← hb]
    funext z
    rw [planeValue,Fin.sum_univ_castSucc]
    simp only [Fin.snoc_last,Fin.snoc_castSucc]
    exact add_eq_left.mpr ((valueMap K e z).map_zero)

theorem finite_plane_add {f g : K × K → K} (hf : finitePlane f) (hg : finitePlane g) :
    finitePlane (f+g) := by
  obtain ⟨d,c,rfl⟩ := hf
  obtain ⟨e,b,rfl⟩ := hg
  obtain ⟨x,hx⟩ := upgrade_value (le_max_left d e) c
  obtain ⟨y,hy⟩ := upgrade_value (le_max_right d e) b
  exact ⟨_,x+y,by rw [value_add,hx,hy]⟩

theorem finite_plane_zero : finitePlane (0 : K × K → K) := ⟨_,_,value_zero 0⟩

theorem finite_plane_sum {ι : Type*} (s : Finset ι) (F : ι → K × K → K)
    (h : ∀ i ∈ s, finitePlane (F i)) : finitePlane (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact finite_plane_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact finite_plane_add (h i (by simp)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem finite_monomial (z : K) (a b : ℕ) :
    finitePlane (fun p : K × K => z * p.1^a * p.2^b) := by
  let i : Fin (a+b+1) := ⟨a,by omega⟩
  have hr : i.rev.val = b := by
    have h := rev_total i
    change a + i.rev.val = a+b at h
    omega
  let l : Layer K (a+b) := Pi.single i z
  let j := Fin.last (a+b)
  let c : Lower K (a+b+1) := Pi.single j l
  refine ⟨_,c,?_⟩
  funext p
  rw [planeValue,Finset.sum_eq_single j]
  · have e : c j = l := Pi.single_eq_same _ _
    rw [e]
    change homValue l p = _
    rw [homValue,Finset.sum_eq_single i]
    · rw [show l i = z from Pi.single_eq_same _ _,hr]
    · intro m _ hm
      rw [show l m = 0 from Pi.single_eq_of_ne hm _,zero_mul,zero_mul]
    · simp
  · intro m _ hm
    rw [show c m = 0 from Pi.single_eq_of_ne hm _]
    exact (valueMap K m.val p).map_zero
  · simp
end
end BiranII
