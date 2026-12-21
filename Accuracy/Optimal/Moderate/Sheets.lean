import Accuracy.Optimal.Moderate.Ink
import QuantumSwitch.Channels.Words

/-! # Applying local maps while retaining a common spectator -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {n : ℕ} {G A B E : Type} [Fintype A] [Fintype B]

abbrev Sheet (n : ℕ) (A G : Type) := (Words n A × G) → ℂ

def fibres (M : Fin n → Matrix B A ℂ) : Sheet n A G →ₗ[ℂ] Sheet n B G where
  toFun v z := ∑ x, Words.tensor M z.1 x * v (x,z.2)
  map_add' _ _ := by funext z; simp [mul_add,Finset.sum_add_distrib]
  map_smul' _ _ := by funext z; simp [Finset.mul_sum,mul_left_comm]

omit [Fintype B] in
theorem fibres_apply (M : Fin n → Matrix B A ℂ) (v : Sheet n A G) (y : Words n B) (g : G) :
    fibres M v (y,g) = ∑ x, Words.tensor M y x * v (x,g) := rfl

theorem fibres_one [DecidableEq A] (v : Sheet n A G) :
    fibres (fun _ => (1 : CMatrix A)) v = v := by
  funext ⟨y,g⟩
  rw [fibres_apply,Words.tensor_one]
  simp [Matrix.one_apply]

theorem fibres_mul (M : Fin n → Matrix E B ℂ) (N : Fin n → Matrix B A ℂ)
    (v : Sheet n A G) : fibres M (fibres N v) = fibres (fun t => M t * N t) v := by
  funext ⟨y,g⟩
  change (Words.tensor M *ᵥ (Words.tensor N *ᵥ fun x => v (x,g))) y =
    (Words.tensor (fun t => M t * N t) *ᵥ fun x => v (x,g)) y
  rw [Matrix.mulVec_mulVec,Words.tensor_mul]

theorem fibres_adjoint [Fintype G] (M : Fin n → Matrix B A ℂ)
    (u : Sheet n A G) (v : Sheet n B G) :
    overlap (fibres M u) v = overlap u (fibres (fun t => (M t)ᴴ) v) := by
  rw [overlap,overlap,Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  change overlap (Words.tensor M *ᵥ fun y => u (y,g)) (fun y => v (y,g)) =
    overlap (fun y => u (y,g)) (Words.tensor (fun t => (M t)ᴴ) *ᵥ fun y => v (y,g))
  rw [← Words.tensor_adjoint,adjoint_pair,Matrix.conjTranspose_conjTranspose]

theorem fibres_iso [Fintype G] [DecidableEq A] {M : Fin n → Matrix B A ℂ}
    (h : ∀ t, (M t)ᴴ * M t = 1) (v : Sheet n A G) : weight (fibres M v) = weight v := by
  apply Complex.ofReal_injective
  rw [← overlap_self,← overlap_self,fibres_adjoint,fibres_mul]
  simp only [h,fibres_one]

def writeSite (t : Fin n) (D : CMatrix B) : Module.End ℂ (Sheet n B G) where
  toFun v z := ∑ y, D (z.1 t) y * v (update z.1 t y,z.2)
  map_add' _ _ := by funext z; simp [mul_add,Finset.sum_add_distrib]
  map_smul' _ _ := by funext z; simp [Finset.mul_sum,mul_left_comm]

theorem writeSite_apply (t : Fin n) (D : CMatrix B) (v : Sheet n B G) (y : Words n B) (g : G) :
    writeSite t D v (y,g) = ∑ b, D (y t) b * v (update y t b,g) := rfl

omit [Fintype A] in
theorem tensor_record (M : Fin n → Matrix B A ℂ) (s : Fin n) (D : CMatrix B)
    (h : Words n B) (g : Words n A) :
    ∑ e, D (h s) e * Words.tensor M (update h s e) g =
      Words.tensor (update M s (D * M s)) h g := by
  simp only [Words.tensor_entry]
  conv => rhs; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), update_self,
    Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), update_self, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun t ht => by rw [update_of_ne (Finset.mem_erase.mp ht).1,
    update_of_ne (Finset.mem_erase.mp ht).1]

theorem writeSite_fibres (M : Fin n → Matrix B A ℂ) (s : Fin n) (D : CMatrix B)
    (v : Sheet n A G) :
    writeSite s D (fibres M v) = fibres (update M s (D * M s)) v := by
  funext ⟨y,g⟩
  simp only [writeSite_apply,fibres_apply,← tensor_record,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

omit [Fintype B] in
theorem fibres_zero {M : Fin n → Matrix B A ℂ} {s : Fin n} (h : M s = 0)
    (v : Sheet n A G) : fibres M v = 0 := by
  funext ⟨y,g⟩
  rw [fibres_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Words.tensor_entry,← Finset.mul_prod_erase _ _ (Finset.mem_univ s),h]
  simp


end QuantumSwitch.Accuracy.Optimal.Moderate
