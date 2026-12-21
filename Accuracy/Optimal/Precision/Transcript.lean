import Accuracy.Optimal.Precision.ArchiveStep
import Accuracy.Optimal.Precision.Campaign

/-!
# Coordinates at a chronological boundary

Only already emitted records are present. The reference and the two
release lists are spectators for the next query.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Moments

variable {m n : ℕ}

abbrev Transcript (k m n : ℕ) := Tape k m × Tape k n × Fin k
abbrev Boundary (k m n : ℕ) (Y M : Register) :=
  Register.of (Transcript k m n × Y × M)

namespace Transcript

def snocA (k m n : ℕ) : Transcript k (m+1) n ≃ Transcript k m n × Release k where
  toFun u := ((Path.drop u.1,u.2),u.1 (Fin.last m))
  invFun v := (Path.snoc _ _ (v.2,v.1.1),v.1.2)
  left_inv u := by
    rcases u with ⟨x,v⟩
    obtain ⟨⟨r,w⟩,rfl⟩ := (Path.snoc _ _).surjective x
    simp
  right_inv v := by simp

def snocB (k m n : ℕ) : Transcript k m (n+1) ≃ Transcript k m n × Release k where
  toFun u := ((u.1,Path.drop u.2.1,u.2.2),u.2.1 (Fin.last n))
  invFun v := (v.1.1,Path.snoc _ _ (v.2,v.1.2.1),v.1.2.2)
  left_inv u := by
    rcases u with ⟨x,y,v⟩
    obtain ⟨⟨r,w⟩,rfl⟩ := (Path.snoc _ _).surjective y
    simp
  right_inv v := by simp

variable {S T : Type} (e : T ≃ S × Release k)

def record (Y M : Register) : T × Y × M ≃ S × Y × Release k × M where
  toFun v := ((e v.1).1,v.2.1,(e v.1).2,v.2.2)
  invFun v := (e.symm (v.1,v.2.2.1),v.2.1,v.2.2.2)
  left_inv v := by simp
  right_inv v := by simp

variable {X Y M N : Register} [Fintype S] [DecidableEq S] [Fintype T]
    (D : Env k K → Matrix Y X ℂ) (I : ADevice k K M N)

def rollout : Matrix (T × Y × N) (S × X × M) ℂ :=
  Iso.perm ((1 : CMatrix S) ⊗ₖ
    Live.process (N := Register.of (Release k × N)) D I)
    (record e Y N) (Equiv.refl _)

omit [Fintype S] [Fintype T] in
theorem rollout_at (v : T × Y × N) (u : S × X × M) :
    rollout e D I v u =
    (1 : CMatrix S) (e v.1).1 u.1 *
      ∑ i, D i v.2.1 u.2.1 * I ((e v.1).2,v.2.2) (i,u.2.2) := rfl

theorem rollout_iso (hD : ∑ i, (D i)ᴴ * D i = 1) (hI : Iᴴ * I = 1) :
    (rollout e D I)ᴴ * rollout e D I = 1 :=
  Iso.perm_iso (Iso.left S (Live.process_iso (N := Register.of (Release k × N)) hD hI)) _ _

omit [Fintype T] in
theorem rollout_apply (v : S × X × M → ℂ) (t : T) (y : Y) (u : N) :
    (rollout e D I *ᵥ v) (t,y,u) =
      ∑ x, ∑ m, (∑ i, D i y x * I ((e t).2,u) (i,m)) * v ((e t).1,x,m) := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,rollout_at,Matrix.one_apply,ite_mul,
    Finset.sum_ite_irrel]

end Transcript

end QuantumSwitch.Accuracy.Optimal.Precision
