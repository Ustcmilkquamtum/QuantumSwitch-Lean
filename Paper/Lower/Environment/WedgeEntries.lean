import Paper.Lower.Environment.Wedge

/-!
# Support, norm and alternating phase of the normalized wedge columns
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

theorem alt_entry {v : Words m R → ℂ} (hv : SymmetricOn (wires R m) (-1) Finset.univ v)
    (x : Words m R) {i j : Fin m} (h : i ≠ j) : v (x ∘ swap i j) = -v x := by
  have hh := congrFun (hv i (Finset.mem_univ i) j (Finset.mem_univ j) h) x
  rwa [Young.S, wires_mul, Pi.smul_apply, neg_one_smul] at hh

theorem column_swap (x : Words m R) {i j : Fin m} (h : i ≠ j) (S : Finset R) :
    column (x ∘ swap i j) S = -column x S := by
  let u := fun U : Finset R => if U = S then (1 : ℂ) else 0
  have hh := alt_entry (alternating u) x h
  simpa [column, Matrix.mulVec, dotProduct, u] using congrArg star hh

omit [Fintype R] [DecidableEq R] in
theorem duplicate {x : Words m R} (hx : ¬ Injective x) :
    ∃ i j, i ≠ j ∧ x ∘ swap i j = x := by
  unfold Injective at hx
  push Not at hx
  obtain ⟨i,j,h,hne⟩ := hx
  refine ⟨i,j,hne,?_⟩
  funext p
  by_cases hi : p = i
  · simp [hi,h]
  by_cases hj : p = j
  · simp [hj,h]
  simp [swap_apply_of_ne_of_ne hi hj]

theorem column_duplicate {x : Words m R} (hx : ¬ Injective x) (S : Finset R) :
    column x S = 0 := by
  obtain ⟨i,j,h,he⟩ := duplicate hx
  have hz := column_swap x h S
  rw [he] at hz
  linear_combination hz / 2

def letters (x : Words m R) := Finset.univ.image x

omit [Fintype R] in
theorem letters_next (x : Words (m+1) R) :
    letters x = insert (x (Fin.last m)) (letters (x ∘ Fin.castSucc)) := by
  ext r
  simp only [letters, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Function.comp_apply]
  constructor
  · rintro ⟨i,rfl⟩
    by_cases h : i = Fin.last m
    · exact .inl (congrArg x h)
    obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last h
    exact .inr ⟨j,rfl⟩
  · rintro (rfl | ⟨j,rfl⟩)
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩

theorem column_entries (x : Words m R) :
    (∀ S, S ≠ letters x → column x S = 0) ∧
    (Injective x → ‖column x (letters x)‖^2 = ((m.factorial : ℝ)⁻¹)) := by
  induction m with
  | zero => simp [column_zero, vacuum, letters]
  | succ m ih =>
    let y := x ∘ Fin.castSucc
    have he (S : Finset R) : column x S = rootFactor m *
        (creation R (x (Fin.last m)) S (letters y) * column y (letters y)) := by
      rw [column_next, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single (letters y)]
      · intro U _ hu
        rw [(ih y).1 U hu,mul_zero]
      · simp
    rw [letters_next]
    constructor
    · intro S hS
      rw [he,creation_entry]
      simp [y,hS]
    · intro hx
      have hy : Injective y := hx.comp (Fin.castSucc_injective _)
      have ho : x (Fin.last m) ∉ letters y := by
        intro h
        obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
        exact i.castSucc_lt_last.ne (hx hi)
      change ‖column x (insert (x (Fin.last m)) (letters y))‖ ^ 2 = _
      rw [he, creation_entry, ite_eq_right ho, ite_eq_left rfl, norm_mul, norm_mul,
        mul_pow, root_norm, mul_pow, parity_norm, (ih y).2 hy, Nat.factorial_succ]
      push_cast
      rw [mul_inv]
      ring

end

end QuantumSwitch.Paper.Lower.Environment
