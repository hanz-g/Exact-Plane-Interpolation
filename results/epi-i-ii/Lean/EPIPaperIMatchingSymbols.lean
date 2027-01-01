import EPIPaperITopSymbolKernel

/-! Paper I, Lemma 3.1. Local surjectivity onto triples consisting
of one divided section and two symbols with the prescribed traces.
The only cross constraint on these two symbols comes from the
divided section. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
variable {A B : Type*} [CommRing A] [CommRing B]
variable {x y t g : A} {p q w u m r : ℕ} {ρ : A →+* B}
variable {a b h j k : ℕ}

variable [IsDomain A] [IsDomain B] [DecompositionMonoid B] (C : Crossing A B)

omit [IsDomain A] [IsDomain B] [DecompositionMonoid B] in
theorem Crossing.central_mem (r : A) (q p a b : ℕ) :
    C.x^a*C.y^b*r ∈ C.pairIdeal q p (q*a) (p*b) := by
  apply Ideal.mul_mem_right
  exact joint_le _ _ _ _ _ _ _ (by
    simpa using! mem_joint C.x C.y C.t q p (q*a) (p*b) a b 0 le_rfl le_rfl)

omit [IsDomain A] [IsDomain B] [DecompositionMonoid B] in
theorem Crossing.shift_previous (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) (hp : 0 < p)
    (h : g ∈ C.pairIdeal q p (q*a-1) (p*b-1)) :
    C.t*g ∈ C.pairIdeal q p (q*a) (p*b) := by
  have u := raise C.x C.t q (q*a-1) h.1
  have v := raise C.y C.t p (p*b-1) h.2
  rw [Nat.sub_add_cancel (Nat.mul_pos hq ha)] at u
  rw [Nat.sub_add_cancel (Nat.mul_pos hp hb)] at v
  exact ⟨u,v⟩

theorem Crossing.matching (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hb : 0 < b)
    (nt : NoTie q p a b) (r : B)
    (f : x ∈ C.profile q p a b (q*a)) (s : y ∈ C.rev.profile p q b a (p*b))
    (fx : (C.ρ C.x)^(a+1) ∣ C.ρ x - (C.ρ C.x)^a*(C.ρ C.y)^b*r)
    (sy : (C.ρ C.y)^(b+1) ∣ C.ρ y - (C.ρ C.x)^a*(C.ρ C.y)^b*r) :
    ∃ g, g ∈ C.pairIdeal q p (q*a) (p*b) ∧
      C.ρ g = (C.ρ C.x)^a*(C.ρ C.y)^b*r ∧
      x-g ∈ C.weight q (q*a+1) ∧ y-g ∈ C.rev.weight p (p*b+1) := by
  obtain ⟨z,rfl⟩ := C.par.onto r
  let c := C.x^a*C.y^b*z
  have ec : C.ρ c = (C.ρ C.x)^a*(C.ρ C.y)^b*C.ρ z := by
    unfold c
    rw [map_mul,map_mul,map_pow,map_pow]
  rw [← ec,← map_sub] at fx sy
  have e := C.central_mem z q p a b
  obtain ⟨u,v,_⟩ := C.top hq hp ha hb e.1 e.2
  obtain ⟨X,hX,rX⟩ := C.off_top hq hp ha hb (Ideal.sub_mem _ f u) fx
  obtain ⟨Y,hY,rY⟩ := C.rev.off_top hp hq hb ha (Ideal.sub_mem _ s v) sy
  obtain ⟨w,l,d,m⟩ := C.split_previous hq hp ha hb nt hX hY
  refine ⟨c + C.t*w,Ideal.add_mem _ e (C.shift_previous ha hb hq hp l),?_,?_,?_⟩
  · rw [map_add,map_mul C.ρ C.t,C.par.vanish,zero_mul,add_zero,ec]
  · rw [show x-(c+C.t*w) = (x-c-C.t*X)+C.t*(X-w) by ring]
    exact Ideal.add_mem _ rX (raise _ _ _ _ d)
  · rw [show y-(c+C.t*w) = (y-c-C.t*Y)+C.t*(Y-w) by ring]
    exact Ideal.add_mem _ rY (raise _ _ _ _ m)

end
end EPI.Incidence.Coble.TwoWeights
