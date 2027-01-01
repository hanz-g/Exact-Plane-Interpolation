import BiranIIBubbleTrace

/-! Restriction to the exceptional lines is represented by the degree-k
initial maps. Requiring individual traces to vanish advances the
corresponding orders independently, including in the empty subset. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K A V U ι : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
  (ev : U → A →ₐ[K] K) (C : V →ₗ[K] A) (T : Frame K A) (u : ι → U) (k : ι → ℕ)

def outerTrace (i : ι) : fatAtMany ev C k u →ₗ[K] Layer K (k i) :=
  (chartSymbol T ev C (u i) (k i)).domRestrict (fatAtMany ev C k u)

omit [Fintype ι] [DecidableEq ι] in
theorem advance_centre (h : ∀ z, cotangentSpan T (ev z)) (i : ι) (v : V) :
    v ∈ fatAt ev C (u i) (k i+1) ↔
      v ∈ fatAt ev C (u i) (k i) ∧ chartSymbol T ev C (u i) (k i) v = 0 := by
  rw [← flag_is_fat ev C T (u i) (cotangent_euler _ _ (h _)) (k i+1),orderFlag,
    Submodule.mem_inf,flag_is_fat ev C T (u i) (cotangent_euler _ _ (h _)),mem_ker]

omit [Fintype ι] in
theorem adjusted_face (h : ∀ z, cotangentSpan T (ev z)) (I : Finset ι) :
    (zerosOn (outerTrace ev C T u k) I).map (fatAtMany ev C k u).subtype =
      fatAtMany ev C (fun i => if i ∈ I then k i+1 else k i) u := by
  ext v
  simp only [Submodule.mem_map,zerosOn,mem_common,mem_ker]
  rw [mem_fatAtMany]
  constructor
  · rintro ⟨w,hw,rfl⟩ i
    have q : w.val ∈ fatAt ev C (u i) (k i) := (mem_fatAtMany ev C k u _).mp w.property i
    split
    · rename_i hi
      exact (advance_centre ev C T u k h i w.val).mpr ⟨q,hw i hi⟩
    · exact q
  intro hv
  have hl : v ∈ fatAtMany ev C k u := by
    rw [mem_fatAtMany]
    intro i
    by_cases hi : i ∈ I
    · have e := hv i
      rw [ite_eq_left hi] at e
      exact ((advance_centre ev C T u k h i v).mp e).1
    · simpa only [ite_eq_right hi] using hv i
  refine ⟨⟨v,hl⟩,?_,rfl⟩
  intro i hi
  have e := hv i
  rw [ite_eq_left hi] at e
  exact ((advance_centre ev C T u k h i v).mp e).2

omit [Fintype ι] in
theorem traced_faces (h : ∀ z, cotangentSpan T (ev z)) :
    outerCount (outerTrace ev C T u k) = outerFace ev C u k := by
  funext I
  rw [outerCount,outerFace,← adjusted_face ev C T u k h,Submodule.finrank_map_subtype_eq]

end
end BiranII
