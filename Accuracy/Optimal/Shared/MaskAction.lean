import Accuracy.Optimal.Shared.Damping
import Accuracy.Optimal.Shared.RowLower

/-! # Operators with identical factors on a selected set of positions -/

open Equiv Matrix MeasureTheory QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian Young

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

omit [Fintype T] in
theorem masked_one (s : Finset (Fin n)) : masked s (1 : CMatrix T) = 1 := by
  simp [masked,Words.tensor_one]

theorem masked_disjoint {s t : Finset (Fin n)} (h : Disjoint s t)
    (A B : CMatrix T) : Commute (masked s A) (masked t B) := by
  unfold Commute SemiconjBy masked
  rw [Words.tensor_mul,Words.tensor_mul]
  congr 1
  funext i
  by_cases hi : i ∈ s
  · simp [Finset.disjoint_left.mp h hi]
  · simp [hi]

theorem masked_complement (s : Finset (Fin n)) (A : CMatrix T) :
    masked s A * masked sᶜ A = wordPower n A := by
  rw [masked,masked,Words.tensor_mul,wordPower]
  congr 1
  funext i
  by_cases hi : i ∈ s <;> simp [hi]

theorem masked_mul_compl (s : Finset (Fin n)) (A B : CMatrix T) :
    masked s A * masked sᶜ B = Words.tensor (fun i => if i ∈ s then A else B) := by
  rw [masked,masked,Words.tensor_mul]
  congr 1
  funext i
  by_cases hi : i ∈ s <;> simp [hi]

theorem masked_wires (s : Finset (Fin n)) (g : Perm (Fin n))
    (h : ∀ i, i ∈ s ↔ g i ∈ s) (A : CMatrix T) :
    Commute (wires T n g) (masked s A) := by
  have he : wires T n g * masked s A * (wires T n g)ᴴ = masked s A := by
    refine (Yoshida.perm_conj g _).trans ?_
    ext u v
    change (∏ t : Fin n, (if t ∈ s then A else 1) (u (g t)) (v (g t))) = _
    rw [masked,Words.tensor_entry]
    exact Fintype.prod_equiv g _ _ fun t => by simp only [← h t]
  have hh := congrArg (fun M => M * wires T n g) he
  rw [Matrix.mul_assoc _ (wires T n g)ᴴ,(wires_unitary T n) g,← map_mul,inv_mul_cancel,
    map_one,Matrix.mul_one] at hh
  exact hh

theorem subtype_preserves (s : Finset (Fin n)) (g : Perm s) (i : Fin n) :
    i ∈ s ↔ Perm.ofSubtype g i ∈ s := by
  by_cases hi : i ∈ s
  · rw [Perm.ofSubtype_apply_of_mem _ hi]
    exact iff_of_true hi (g ⟨i,hi⟩).property
  · rw [Perm.ofSubtype_apply_of_not_mem _ hi]

theorem masked_sym_commute (s t : Finset (Fin n)) (A : CMatrix T)
    (h : ∀ g : Perm t, ∀ i, i ∈ s ↔ Perm.ofSubtype g i ∈ s) :
    Commute (subsetSym (wires T n) t) (masked s A) := by
  unfold Commute SemiconjBy subsetSym
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun g _ => (masked_wires s _ (h g) A).eq)

theorem masked_sym (s : Finset (Fin n)) (A : CMatrix T) :
    Commute (subsetSym (wires T n) s) (masked s A) :=
  masked_sym_commute s s A (subtype_preserves s)

theorem masked_sym_compl (s : Finset (Fin n)) (A : CMatrix T) :
    Commute (subsetSym (wires T n) s) (masked sᶜ A) :=
  masked_sym_commute sᶜ s A (fun g i => by
    rw [Finset.mem_compl,Finset.mem_compl]
    exact not_congr (subtype_preserves s g i))

theorem masked_sym_root (s : Finset (Fin n)) {A : CMatrix T} (ha : 0 ≤ A) :
    let G := masked s (CFC.sqrt A)
    G * subsetSym (wires T n) s * Gᴴ = masked s A * subsetSym (wires T n) s := by
  intro G
  unfold G
  rw [masked_adjoint,(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq,
    Matrix.mul_assoc,(masked_sym s _).eq,← Matrix.mul_assoc,masked_mul,
    CFC.sqrt_mul_sqrt_self _ ha]

end QuantumSwitch.Accuracy.Optimal.Shared
