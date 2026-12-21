import QuantumSwitch.Haar.Operator

/-!
# A total-degree filtration on mixed unitary polynomials

Each entry of a unitary and each conjugate entry costs one factor.
The definition allows finite sums and products without introducing
an assumption on the independence of the resulting functions.
-/

open Matrix QIT
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared

variable {E : Type} [Fintype E] [DecidableEq E]

inductive Mixed : ℕ → (Haar.Frame E → ℂ) → Prop where
  | const (n : ℕ) (z : ℂ) : Mixed n (fun _ => z)
  | entry (a b : E) : Mixed 1 (fun V => V.val a b)
  | conj_entry (a b : E) : Mixed 1 (fun V => conj (V.val a b))
  | add {n : ℕ} {f g : Haar.Frame E → ℂ} (hf : Mixed n f) (hg : Mixed n g) :
      Mixed n (fun V => f V + g V)
  | mul {n m : ℕ} {f g : Haar.Frame E → ℂ} (hf : Mixed n f) (hg : Mixed m g) :
      Mixed (n+m) (fun V => f V * g V)
  | mono {n m : ℕ} {f : Haar.Frame E → ℂ} (hf : Mixed n f) (h : n ≤ m) : Mixed m f

namespace Mixed

variable {n m : ℕ} {f g : Haar.Frame E → ℂ}

theorem sum {I : Type} (s : Finset I) {F : I → Haar.Frame E → ℂ}
    (h : ∀ i ∈ s, Mixed n (F i)) : Mixed n (fun V => ∑ i ∈ s, F i V) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Mixed.const (E:=E) n 0)
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self _ _)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem «conj» (hf : Mixed n f) : Mixed n (fun V => conj (f V)) := by
  induction hf with
  | const n z => exact const n _
  | entry i j => exact conj_entry _ _
  | conj_entry i j => simpa only [starRingEnd_self_apply] using (entry (E:=E) i j)
  | add _ _ h k => simpa only [map_add] using h.add k
  | mul _ _ h k => simpa only [map_mul] using h.mul k
  | mono _ h k => exact k.mono h

theorem scale (hf : Mixed n f) (z : ℂ) : Mixed n (fun V => z * f V) := by
  simpa only [zero_add] using (const 0 z).mul hf

theorem mul_const (hf : Mixed n f) (z : ℂ) : Mixed n (fun V => f V * z) := by
  simpa only [add_zero] using hf.mul (const 0 z)

theorem neg (hf : Mixed n f) : Mixed n (fun V => -f V) := by
  simpa only [neg_one_mul] using hf.scale (-1)

theorem sub (hf : Mixed n f) (hg : Mixed n g) : Mixed n (fun V => f V - g V) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem regular [Nonempty E] (hf : Mixed n f) : Haar.Regular f := by
  induction hf with
  | const n z => exact Haar.Regular.const _
  | entry i j => exact Haar.Regular.entry _ _
  | conj_entry i j => exact (Haar.Regular.entry i j).conj
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k
  | mono _ _ h => exact h

end Mixed
end QuantumSwitch.Accuracy.Optimal.Shared
