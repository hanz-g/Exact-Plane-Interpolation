import BiranIIOldStalks

/-! The low-degree non-normalized Čech complex in one common
    rational trivialization: use all tuples of chart indices. -/
namespace BiranII
noncomputable section
variable {K L ρ : Type*} [Field K] [Field L] [Algebra K L]
  (R : ρ → CoefficientChart K L) (S : ρ → Set (Submodule K L))

abbrev CechFaces (L ρ : Type*) := ρ → ρ → L
abbrev CechTriples (L ρ : Type*) := ρ → ρ → ρ → L

def facesSpace : Submodule K (CechFaces L ρ) :=
  Submodule.pi Set.univ fun i => Submodule.pi Set.univ (pairSection R S i)

def triplesSpace : Submodule K (CechTriples L ρ) :=
  Submodule.pi Set.univ fun i => Submodule.pi Set.univ fun j =>
    Submodule.pi Set.univ fun k => ⨅ M ∈ S i ∩ S j ∩ S k,
      Submodule.comap (LinearMap.mulRight K (R i).frame) M

theorem mem_faces (f : CechFaces L ρ) : f ∈ facesSpace R S ↔
    ∀ i j, f i j ∈ pairSection R S i j := by
  simp only [facesSpace,Submodule.mem_pi,Set.mem_univ,forall_const]

theorem mem_triples (f : CechTriples L ρ) : f ∈ triplesSpace R S ↔
    ∀ i j k, ∀ M ∈ S i ∩ S j ∩ S k, f i j k * (R i).frame ∈ M := by
  simp only [triplesSpace,Submodule.mem_pi,Set.mem_univ,forall_const,Submodule.mem_iInf]
  rfl

def deltaZero (K L ρ : Type*) [Field K] [Field L] [Algebra K L] :
    (ρ → L) →ₗ[K] CechFaces L ρ where
  toFun z i j := z j - z i
  map_add' := by
    intro z w
    ext i j
    simp only [Pi.add_apply]
    ring
  map_smul' := by
    intro c z
    ext i j
    simp [smul_sub]

def deltaOne (K L ρ : Type*) [Field K] [Field L] [Algebra K L] :
    CechFaces L ρ →ₗ[K] CechTriples L ρ where
  toFun g i j k := g j k - g i k + g i j
  map_add' := by
    intro z w
    ext i j k
    simp only [Pi.add_apply]
    ring
  map_smul' := by
    intro c z
    ext i j k
    simp [smul_sub,smul_add]

end
end BiranII
