import Accuracy.Optimal.Moderate.Transport

/-!
# Exposing the reference and visible output as two wave coordinates
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

variable {n m k : ℕ} {G H S T : Type}

def atPair (x : Site n → Fin k) : Pairs n k :=
  fun i => (x (stored i),x (half i))

def waveLayout (e : G ≃ Pair k × H) :
    ((Site n → Fin k) × H) ≃ Sheets n k G where
  toFun z := (atPair z.1,e.symm ((z.1 ref,z.1 target),z.2))
  invFun z := (unpair (fun i => i.elim (e z.2).1 z.1),(e z.2).2)
  left_inv z := by
    simp only [Equiv.apply_symm_apply]
    refine Prod.ext ?_ rfl
    funext s
    rcases s with (_|i)|(_|i) <;> rfl
  right_inv z := by
    refine Prod.ext rfl ?_
    exact e.symm_apply_apply _

def wave (e : G ≃ Pair k × H) : Table n k G ≃ₗ[ℂ] Wave n (Fin k) H where
  toFun u := u ∘ waveLayout e
  invFun u := u ∘ (waveLayout e).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := by funext s; simp
  right_inv u := by funext s; simp

theorem wave_apply (e : G ≃ Pair k × H) (u : Table n k G) (x : Site n → Fin k) (z : H) :
    wave e u (x,z) = u (atPair x,e.symm ((x ref,x target),z)) := rfl

theorem wave_pair (e : G ≃ Pair k × H) (u : Table n k G) (x : Option (Fin n) → Pair k) (z : H) :
    group 1 (wave e u) (x,z) = u (x ∘ some,e.symm (x none,z)) := rfl

@[simp] theorem wave_weight [Fintype G] [Fintype H] (e : G ≃ Pair k × H) (u : Table n k G) :
    weight (wave e u) = weight u := (waveLayout e).sum_comp (fun s => ‖u s‖^2)

theorem wave_overlap [Fintype G] [Fintype H] (e : G ≃ Pair k × H) (u v : Table n k G) :
    overlap (wave e u) (wave e v) = overlap u v :=
  (waveLayout e).sum_comp (fun s => conj (u s) * v s)

theorem ports_swap [DecidableEq S] [Fintype T] [DecidableEq T] (e : Fin m ↪ S)
    (i j : Fin m) (v : Vec S T G) (x : S → T) (g : G) :
    (ports e).act (wires T m (swap i j)) v (x,g) = v (x ∘ swap (e i) (e j),g) := by
  change (wires T m (swap i j) *ᵥ (fun y => v (overwrite e x y,g))) (x ∘ e) = _
  rw [wires_mul]
  suffices overwrite e x ((x ∘ e) ∘ swap i j) = x ∘ swap (e i) (e j) by simp only [this]
  funext s
  by_cases hs : ∃ r, e r = s
  · obtain ⟨r,rfl⟩ := hs
    rw [overwrite_in]
    by_cases hr : r = i
    · subst r; simp
    by_cases hj : r = j
    · subst r; simp
    simp [swap_apply_of_ne_of_ne hr hj,swap_apply_of_ne_of_ne (e.injective.ne hr) (e.injective.ne hj)]
  · rw [overwrite_out e (not_exists.mp hs),Function.comp_apply,
      swap_apply_of_ne_of_ne (Ne.symm (not_exists.mp hs i)) (Ne.symm (not_exists.mp hs j))]


end QuantumSwitch.Accuracy.Optimal.Moderate
