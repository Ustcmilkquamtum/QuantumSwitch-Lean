import Paper.Lower.Environment.WedgeEntries
import Mathlib.Data.Fintype.Perm

/-!
# The repeated exterior contraction is exactly the alternating projection
-/

namespace QuantumSwitch.Paper.Lower.Environment

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open scoped ComplexConjugate

noncomputable section

open Young Equiv

variable {m : ℕ} {R : Type} [Fintype R] [DecidableEq R]

theorem orbit_product {v : Words m R → ℂ} (hv : SymmetricOn (wires R m) (-1) Finset.univ v)
    (x : Words m R) (S : Finset R) (g : Perm (Fin m)) :
    column (x ∘ g) S * v (x ∘ g) = column x S * v x := by
  induction g using Perm.swap_induction_on' with
  | one => rfl
  | mul_swap g i j hij ih =>
    change column ((x ∘ g) ∘ swap i j) S * v ((x ∘ g) ∘ swap i j) = _
    rw [column_swap _ hij, alt_entry hv _ hij, neg_mul_neg, ih]

omit [Fintype R] in
theorem same_letters {x y : Words m R} (hy : Injective y) (h : letters x = letters y) :
    ∃ g : Perm (Fin m), x ∘ g = y := by
  have he (i : Fin m) : ∃ j, x j = y i := by
    have hi : y i ∈ letters x := by rw [h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
    exact ⟨j,hj⟩
  choose f hf using he
  have hinj : Injective f := by
    intro i j hij
    apply hy
    rw [← hf, ← hf, hij]
  exact ⟨Equiv.ofBijective f ⟨hinj,Finite.injective_iff_surjective.mp hinj⟩, funext hf⟩

theorem wedge_on_alt {v : Words m R → ℂ} (hv : SymmetricOn (wires R m) (-1) Finset.univ v)
    {x : Words m R} (hx : Injective x) :
    (wedge R m *ᵥ v) (letters x) = (m.factorial : ℂ) * (column x (letters x) * v x) := by
  let f := fun g : Perm (Fin m) => x ∘ g
  have hf : Injective f := by
    intro g h he
    exact Equiv.ext fun i => hx (congrFun he i)
  have hs : (∑ g : Perm (Fin m), column x (letters x) * v x) =
      (wedge R m *ᵥ v) (letters x) := by
    refine Fintype.sum_of_injective f hf _ (fun y => column y (letters x) * v y) ?_ ?_
    · intro y hy
      by_cases hi : Injective y
      · rw [(column_entries y).1 _ (fun h => hy (same_letters hi h)), zero_mul]
      · rw [column_duplicate hi, zero_mul]
    · intro g
      exact (orbit_product hv x _ g).symm
  rw [← hs, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

def antiTest (R : Type) [Fintype R] [DecidableEq R] (m : ℕ) :=
  (wedge R m)ᴴ * wedge R m

theorem anti_fixed {v : Words m R → ℂ} (hv : SymmetricOn (wires R m) (-1) Finset.univ v) :
    antiTest R m *ᵥ v = v := by
  rw [antiTest, ← Matrix.mulVec_mulVec]
  funext x
  change (∑ S, conj (column x S) * (wedge R m *ᵥ v) S) = v x
  by_cases hx : Injective x
  · rw [Finset.sum_eq_single (letters x)]
    · rw [wedge_on_alt hv hx]
      have he : conj (column x (letters x)) * column x (letters x) =
          (m.factorial : ℂ)⁻¹ := by
        rw [Complex.conj_mul', ← Complex.ofReal_pow, (column_entries x).2 hx]
        push_cast
        rfl
      have hd : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      calc
        _ = (m.factorial : ℂ) * (conj (column x (letters x)) * column x (letters x)) * v x := by ring
        _ = _ := by rw [he,mul_inv_cancel₀ hd,one_mul]
    · intro S _ hS; simp [(column_entries x).1 S hS]
    · simp
  · obtain ⟨i,j,h,he⟩ := duplicate hx
    have hh := alt_entry hv x h
    rw [he] at hh
    have hz : v x = 0 := by linear_combination hh / 2
    simp [column_duplicate hx,hz]

theorem anti_test (R : Type) [Fintype R] [DecidableEq R] (m : ℕ) :
    Tests (-1) Finset.univ (antiTest R m) := by
  have hi (v : Words m R → ℂ) :
      SymmetricOn (wires R m) (-1) Finset.univ (antiTest R m *ᵥ v) := by
    rw [antiTest, ← Matrix.mulVec_mulVec]
    exact alternating _
  refine ⟨⟨?_,?_⟩,hi,fun _ => anti_fixed⟩
  · simp [antiTest, Matrix.conjTranspose_mul]
  · exact matrix_ext fun v => by rw [← Matrix.mulVec_mulVec, anti_fixed (hi v)]

end

end QuantumSwitch.Paper.Lower.Environment
