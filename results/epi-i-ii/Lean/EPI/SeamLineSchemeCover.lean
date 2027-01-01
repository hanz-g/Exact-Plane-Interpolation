import EPI.SeamLineSchemeOverlap

/-! Every prime of both charts is hit by actual center pieces of this one smoothing. -/
namespace EPI.Incidence.Coble.LineScheme
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPI.Incidence.Coble.ParameterOpen
variable {e : FieldOfDefinition →+* K} {F : H 3 K} {i k : Fin 2}
variable {U W : ParameterOpen.Window e F} {Q Q' : NormalBase.Quartics (point e)}
open EPI.Incidence.Coble.Normal
variable {v₀ : Ten → Geometric K × Geometric K} {q f : Bridge.Bin (Geometric K)}
variable {Y : FastContacts.Family e v₀ q} {V : LocalDisk.Cover Y f}
abbrev Label (V : LocalDisk.Cover Y f) := Fin 2 × Selected V

def algebra (Q : NormalBase.Quartics (point e)) (j : Label V) :=
  j.2.val.piece Q j.1

def localMap (Q : NormalBase.Quartics (point e)) (j : Label V) :
    affine (Surface (algebra Q j)) ⟶ LineScheme.line K := pieceMap j.2.val Q j.1

instance localMap_open (j : Label V) : IsOpenImmersion (localMap Q j) :=
  open_piece

theorem prime_missed {B : Type u} [CommRing B] {J : Type u} {g : J → B}
    (h : Ideal.span (Set.range g) = ⊤) (x : PrimeSpectrum B) :
    ∃ j, g j ∉ x.asIdeal := by
  by_contra! k
  apply x.isPrime.ne_top
  apply top_unique
  rw [← h,Ideal.span_le]
  rintro _ ⟨j,rfl⟩
  exact k j

theorem covers (b : Resolution V) (Q : NormalBase.Quartics (point e)) (x : LineScheme.line K) :
    ∃ (j : Label V), ∃ y, localMap Q j y = x := by
  obtain ⟨i,z,rfl⟩ := cover K x
  obtain ⟨U,l⟩ := prime_missed (b.source Q i) z
  exact ⟨⟨i,U⟩,piece_range (U:=U.val) (Q:=Q) (i:=i) z l⟩

def whole (b : Resolution V) (Q : NormalBase.Quartics (point e)) :
    (LineScheme.line K).OpenCover.{u} :=
  Scheme.Cover.mkOfCovers (Label V) (fun j => affine (Surface (algebra Q j)))
    (localMap Q) (covers b Q) (fun _ => inferInstance)

end
end EPI.Incidence.Coble.LineScheme
