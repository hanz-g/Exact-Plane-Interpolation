import BiranIIPullback
import BiranIIFatPoints
import BiranIICotangent

/-! Sections on a blowup, computed as rational sections regular away
    from the centre and on every exceptional chart. They are not
    assumed to extend to the old surface. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K A L U ι : Type*} [Field K] [CommRing A] [Algebra K A] [IsDomain A]
  [Field L] [Algebra K L] [Algebra A L] [IsFractionRing A L] [IsScalarTower K A L]
  (ev : U → A →ₐ[K] K) (W : Submodule K L)

def fieldEmbedding (K A L : Type*) [Field K] [CommRing A] [Algebra K A]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] : A →ₗ[K] L :=
  (IsScalarTower.toAlgHom K A L).toLinearMap

def oldSpace : Submodule K A := W.comap (fieldEmbedding K A L)

def onBlowup (u : U) (n : ℕ) : Submodule K L where
  carrier := {z | exceptionalOrder (atPoint (ev u)) n z}
  zero_mem' := by
    intro f _ _
    rw [zero_div]
    exact zero_mem _
  add_mem' := by
    intro z z' hz hz' f h e
    rw [add_div]
    exact add_mem (hz f h e) (hz' f h e)
  smul_mem' := by
    intro c z hz f h e
    rw [Algebra.smul_def,IsScalarTower.algebraMap_apply K A L,mul_div_assoc]
    exact mul_mem ((reesChart _ _ _).algebraMap_mem _) (hz f h e)

def upstairs (n : ι → ℕ) (x : ι → U) : Submodule K L :=
  W ⊓ ⨅ i, onBlowup (L := L) ev (x i) (n i)

omit [IsDomain A] [IsFractionRing A L] in
theorem mem_upstairs (n : ι → ℕ) (x : ι → U) (z : L) :
    z ∈ upstairs ev W n x ↔ z ∈ W ∧ ∀ i, exceptionalOrder (atPoint (ev (x i))) (n i) z := by
  rw [upstairs,Submodule.mem_inf,Submodule.mem_iInf]
  rfl

variable [CharZero K] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (T : Frame K A) (ht : ∀ z, cotangentSpan T (ev z))

include ht in
theorem reconcile_sections [Nonempty ι] (n : ι → ℕ) (x : ι → U) :
    (fatAtMany ev (oldSpace (A := A) W).subtype n x).map
      ((fieldEmbedding K A L).comp (oldSpace (A := A) W).subtype) = upstairs ev W n x := by
  ext z
  rw [Submodule.mem_map,mem_upstairs]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v.property,fun i => ideal_exceptional _ ((mem_fatAtMany _ _ _ _ _).mp hv i)⟩
  · rintro ⟨hz,h⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨a,_,rfl⟩ := (exceptional_descent T _ (cotangent_euler _ _ (ht (x i))) _ z).mp (h i)
    refine ⟨⟨a,hz⟩,(mem_fatAtMany _ _ _ _ _).mpr ?_,rfl⟩
    intro j
    exact (exceptional_ideal_iff (L := L) T _ (cotangent_euler _ _ (ht (x j))) _ a).mp (h j)

include ht in
theorem section_dimension [Nonempty ι] (n : ι → ℕ) (x : ι → U) :
    finrank K (upstairs ev W n x) =
      finrank K (fatAtMany ev (oldSpace (A := A) W).subtype n x) := by
  rw [← reconcile_sections ev W T ht]
  let f := (fieldEmbedding K A L).comp (oldSpace (A := A) W).subtype
  have hi : Function.Injective f := by
    intro v w h
    exact Subtype.ext (IsFractionRing.injective A L h)
  exact (Submodule.equivMapOfInjective f hi
    (fatAtMany ev (oldSpace (A := A) W).subtype n x)).finrank_eq.symm

include ht in
theorem centre_dimension (u : U) (j : ℕ) :
    finrank K (upstairs ev W (fun _ : Unit => j) (fun _ => u)) =
      finrank K (fatAt ev (oldSpace (A := A) W).subtype u j) := by
  rw [section_dimension ev W T ht]
  rw [fatAtMany,iInf_const]
end
end BiranII
