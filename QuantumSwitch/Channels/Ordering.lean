import QuantumSwitch.Channels.KrausTensor
import QuantumSwitch.Circuits.Kraus

/-!
# Operators for a complete switch of any finite number of channels

A list here is in *matrix product* order. The last element is the first
query, as composition of operators acts on a column vector from the right.
A control label is a permutation of a fixed enumeration of the inputs.
-/

open QIT Matrix
noncomputable section
namespace QuantumSwitch.Orders

variable {L T : Type} [Fintype T] [DecidableEq T]

def sequence (X : L → CMatrix T) : List L → CMatrix T
  | [] => 1
  | i :: l => X i * sequence X l

theorem sequence_append (X : L → CMatrix T) (l m : List L) :
    sequence X (l ++ m) = sequence X l * sequence X m := by
  induction l with
  | nil => simp [sequence]
  | cons i l ih => simp [sequence, ih, Matrix.mul_assoc]

theorem sequence_linear [DecidableEq L] (l : List L) (h : l.Nodup) :
    Circuit.SlotLinear l.toFinset (fun X : L → CMatrix T => sequence X l) := by
  induction l with
  | nil => constructor <;> simp [sequence]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    have hn : i ∉ l.toFinset := by simpa
    have H := ih hl
    simp only [List.toFinset_cons]
    constructor
    · intro X Y e
      rw [sequence, sequence, e i (Finset.mem_insert_self _ _),
        H.congr X Y (fun j hj => e j (Finset.mem_insert_of_mem hj))]
    · intro j hj X A B
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp only [sequence, Function.update_self, H.update_outside hn, Matrix.add_mul]
      · have hij : i ≠ j := fun h => hn (h.symm ▸ hj)
        simp only [sequence, Function.update_of_ne hij, H.add j hj, Matrix.mul_add]
    · intro j hj X z A
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp only [sequence, Function.update_self, H.update_outside hn, Matrix.smul_mul]
      · have hij : i ≠ j := fun h => hn (h.symm ▸ hj)
        simp only [sequence, Function.update_of_ne hij, H.smul j hj, Matrix.mul_smul]

/-- Each label occurs exactly once in the displayed list. -/
structure Enumeration (L : Type) where
  order : List L
  nodup : order.Nodup
  all : ∀ i, i ∈ order

namespace Enumeration

variable (e : Enumeration L)

theorem permuted_nodup (π : Equiv.Perm L) : (e.order.map π).Nodup :=
  e.nodup.map π.injective

theorem permuted_all (π : Equiv.Perm L) (i : L) : i ∈ e.order.map π :=
  List.mem_map.mpr ⟨π.symm i, e.all _, π.apply_symm_apply _⟩

def controlled [DecidableEq (Equiv.Perm L)] (X : L → CMatrix T) :
    CMatrix (Equiv.Perm L × T) :=
  Matrix.of fun u v => if u.1 = v.1 then sequence X (e.order.map u.1) u.2 v.2 else 0

/-- A single coherent amplitude, multilinear in all inputs. -/
def amplitude [DecidableEq (Equiv.Perm L)] : KrausTensor.Amplitude L T (Equiv.Perm L × T) where
  toFun := e.controlled
  map_update_add' := by
    intro inst X i A B
    ext ⟨π,u⟩ ⟨σ,v⟩
    have h := (sequence_linear (T := T) _ (e.permuted_nodup π)).add i
      (List.mem_toFinset.mpr (e.permuted_all π i)) X A B
    by_cases he : π = σ
    · subst σ
      simp [controlled, h]
    · simp [controlled, he]
  map_update_smul' := by
    intro inst X i z A
    ext ⟨π,u⟩ ⟨σ,v⟩
    have h := (sequence_linear (T := T) _ (e.permuted_nodup π)).smul i
      (List.mem_toFinset.mpr (e.permuted_all π i)) X z A
    by_cases he : π = σ
    · subst σ
      simp [controlled, h]
    · simp [controlled, he]

end Enumeration
end QuantumSwitch.Orders
