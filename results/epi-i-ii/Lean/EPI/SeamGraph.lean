import EPI.SeamResponseKernel

/-! A graph of partial responses suffices. No global choice of representatives of the cokernel is needed. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


open Bridge BiranII
variable {A : Type*} [CommRing A] {P : Bin A} {B C' : Bin (Bin K)}

variable {x : Point K} {p q : Bin K} {F : H 3 K}

open EPI.Leading

variable {a b : Rat K}

variable {T : Type*} [CommRing T] {u w : Fin (m+1) → A} {c : A}

variable {W R' : Fin (m+1) → R K}

variable {w r g₀ g₁ : Levels → R K}

variable {w' r' : Levels → R K} {z z' : Fin 11 → K}

open EPIShared.ActualAtSitesMatrix
variable {ι : Type*} {l : ι → ℕ}

variable {ξ η : Aux K}

variable {y : Fixed v}


def graph (x : Point K) (j f : R K) (T : Submodule K (Outputs K)) :
    Submodule K (Obstructions x j f × (Fin 11 → K)) where
  carrier := {b | ∃ w : Levels → R K, readRows sizes w ∈ T ∧ residue x j f w = b.1 ∧
    Response x f w b.2}
  zero_mem' := ⟨0,by rw [map_zero]; exact T.zero_mem,map_zero _,response_zero _ _⟩
  add_mem' := by
    rintro a b ⟨w,h,e,v⟩ ⟨u,k,p,t⟩
    exact ⟨w+u,by rw [map_add]; exact T.add_mem h k,by rw [map_add,e,p]; rfl,v.add t⟩
  smul_mem' := by
    rintro a b ⟨w,h,e,v⟩
    exact ⟨a • w,by rw [map_smul]; exact T.smul_mem _ h,by rw [map_smul,e]; rfl,v.smul _⟩

def forget (x : Point K) (j f : R K) (T : Submodule K (Outputs K)) :=
  (LinearMap.fst K _ _).domRestrict (graph x j f T)

def observe (x : Point K) (j f : R K) (T : Submodule K (Outputs K)) :=
  (LinearMap.snd K _ _).domRestrict (graph x j f T)

def Supplies (x : Point K) (f : R K) (T : Submodule K (Outputs K)) :=
  ∀ z : Fin 11 → K, ∃ w, readRows sizes w ∈ T ∧ Response x f w z

variable {D : Submodule K (Outputs K)}


theorem forget_injective [CharZero K] (e : FieldOfDefinition →+* K)
    (a : Nodal (point e) j) (u : Aligned (point e) f) (T : Submodule K (Outputs K)) :
    Function.Injective (forget (point e) j f T) := by
  intro b c eq
  obtain ⟨w,_,bw,br⟩ := b.property
  obtain ⟨w',_,cw,cr⟩ := c.property
  exact Subtype.ext (Prod.ext eq (br.same e a u cr (bw.trans (eq.trans cw.symm))))

theorem observe_onto (j : R K) (l : Supplies x f D) :
    Function.Surjective (observe x j f D) := by
  intro z
  obtain ⟨w,h,t⟩ := l z
  exact ⟨⟨(residue x j f w,z),w,h,rfl,t⟩,rfl⟩

theorem fills [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (z : Equation (point e) F) (u : Aligned (point e) f)
    (l : space (point e) (affine F) f ≤ D) (t : Supplies (point e) f D) : D = ⊤ := by
  have k := forget_injective e (node e z) u D
  have r := LinearMap.finrank_le_finrank_of_injective k
  have s := LinearMap.finrank_le_finrank_of_surjective (observe_onto (affine F) t)
  rw [finrank_pi,Fintype.card_fin] at s
  have b : finrank K (Obstructions (point e) (affine F) f) = 11 := fixed_cokernel e z u
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show _ = _ from le_antisymm r (b.le.trans s))).mp k
  apply top_unique
  intro y _
  obtain ⟨a,h⟩ := onto ((space (point e) (affine F) f).mkQ y)
  obtain ⟨w,m,p,_⟩ := a.property
  have e' := p.trans h
  change Submodule.Quotient.mk (readRows sizes w) =
    (Submodule.Quotient.mk y : Obstructions (point e) (affine F) f) at e'
  exact (D.sub_mem_iff_right m).mp (l ((Submodule.Quotient.eq _).mp e'))

end
end EPI.Incidence.Coble.Seam
