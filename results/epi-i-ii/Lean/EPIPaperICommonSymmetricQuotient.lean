import EPIPaperICommonSymmetricDivision

/-! Read the top quotient of a symmetric section, including its value in the symmetric algebra of the quotient. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v
variable {A B : Type u} [CommRing A] [CommRing B] {m : ℕ}

open CategoryTheory EPI.NativeSymmetricLineQuotient EPI.NativeSymmetricLineFilteredDivision
variable {V W : ModuleCat.{u} A}

theorem form_top {R : Type*} [CommRing R] (φ : A →+* R) (x : R) (v : Fin (m+1) → A) :
    form φ 0 x v = φ (v (Fin.last m)) * x ^ m := by
  unfold form
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ (Fin.last m))]
  · simp
  intro i _ h
  have l := Fin.lt_last_iff_ne_last.mpr h
  have e : m-i.val ≠ 0 := (Nat.sub_pos_of_lt (show i.val < m from l)).ne'
  rw [zero_pow e,mul_zero,mul_zero]

theorem quotient (b : Module.Basis Bool A V) (q : V ⟶ W) (h : q (b false) = 0)
    (v : Fin (m+1) → A) :
    (ModuleCat.symmetricPower.map q m (write b m v)).val =
      algebraMap A (SymmetricAlgebra A W) (v (Fin.last m)) *
        (SymmetricAlgebra.ι A W (q (b true))) ^ m := by
  rw [ModuleCat.symmetricPower.coe_map_apply_eq_mapₛₗ]
  have e := map_val q.hom b v
  change SymmetricAlgebra.mapₛₗ q.hom _ =
    form _ (SymmetricAlgebra.ι A W (q (b false))) (SymmetricAlgebra.ι A W (q (b true))) v at e
  rw [e,h,map_zero,form_top]

theorem quotient_zero (b : Module.Basis Bool A V) (q : V ⟶ W)
    (hq : Function.Surjective q.hom) (hk : LinearMap.ker q.hom = Submodule.span A {b false})
    (v : Fin (m+2) → A) :
    (ModuleCat.symmetricPower.map q (m+1)) (write b (m+1) v) = 0 ↔ v (Fin.last (m+1)) = 0 := by
  have t := (actual_native_symmetric_line_quotient_exact b false q hq hk m).2.1
  rw [t]
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨u,rfl⟩ := (write b m).surjective x
    rw [multiply] at h
    rw [← (write b (m+1)).injective h]
    simp [appendZero]
  intro h
  refine ⟨write b m (Fin.init v),?_⟩
  rw [multiply,appendZero,← h,Fin.snoc_init_self]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
