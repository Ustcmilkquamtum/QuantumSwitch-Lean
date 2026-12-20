import Paper.Lower.Pattern.Collect

/-!
# Fixed-pattern estimate for the two mixed derivative vectors
-/

namespace QuantumSwitch.Paper.Lower.Pattern

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Haar (BiPoly BiHom bvalue mixed)
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Environment
open scoped ComplexConjugate

noncomputable section

variable {N q k : ℕ} {T X L : Register} [Nonempty T] {R : Type}
    [Fintype R] [DecidableEq R] [Nonempty R]
    (c : Comb T X (L.tensor T) N) (ι : R ↪ T × T) (A B : Finset (Fin N))
    (b : Base T (T × T) N) (z₀ z₁ : T × X → ℂ) (l₀ l₁ : L)
    (W V : Matrix (T × R) T ℂ) {a τ : ℝ}

/-- Pointwise form of the deterministic part of the overlap estimate. The
replacement probability and the Haar law are not needed at this step. -/
theorem fixed (hd : Disjoint A B) (ha : A.card ≤ q) (hb : B.card ≤ q)
    (hz₀ : weight z₀ = 1) (hz₁ : weight z₁ = 1) (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1)
    (hk : (k : ℝ) / Fintype.card R ≤ 1/2) (hτ : 0 < τ) (ht : τ ≤ 1)
    (hwa : TailBound (block W) q k a) (hva : TailBound (block V) q k a) :
    let G := filling ι A B b.family W V
    let u := w0 (F c ι A B b.family z₀ l₀) W V
    let v := w1 (F c ι A B b.family z₁ l₁) W V
    ‖∑ o, ∑ i, ∑ j, conj (v o i j) * u o i j‖ ≤
      8 * ((k : ℝ) / Fintype.card R + τ) *
        ((∑ o, ∑ i, ∑ j, ‖u o i j‖^2) + (∑ o, ∑ i, ∑ j, ‖v o i j‖^2)) +
      8 * τ⁻¹ * (reversed c G z₀ l₀ A B + reversed c G z₁ l₁ B A) +
      8 * (1 + (q : ℝ) / Fintype.card R)^2 * (2 * (q : ℝ)^2 * a) := by
  dsimp only
  by_cases he : A = ∅ ∨ B = ∅
  · have h₀ := (empty_vectors c ι A B b.family z₀ l₀ W V hd he).1
    have h₁ := (empty_vectors c ι A B b.family z₁ l₁ W V hd he).2
    have h' := hwa.nonneg
    rw [h₀,h₁]
    rcases he with he|he <;> simp [he,reversed] <;> positivity
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr
    (Finset.nonempty_iff_ne_empty.mpr (not_or.mp he).1))
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr
    (Finset.nonempty_iff_ne_empty.mpr (not_or.mp he).2))
  let D := tracks A B hd hm hn
  let d := Classical.arbitrary (T × T)
  let b' := filled ι A B b hw hv
  have he' (p : Fin (m+1)) : b'.family (D.left p) = embed ι (block W) := by
    exact ite_eq_left (A.orderEmbOfFin_mem hm p)
  have hf' (t : Fin (n+1)) : b'.family (D.right t) = embed ι (block V) := by
    have hB : D.right t ∈ B := B.orderEmbOfFin_mem hn t
    change filling ι A B b.family W V (D.right t) = _
    rw [filling,ite_eq_right (Finset.disjoint_left.mp hd.symm hB),ite_eq_left hB]
  rw [hm] at ha
  rw [hn] at hb
  have s₀ := (supported_pair c b' z₀ l₀ d ι D he' hf').1
  have s₁ := (supported_pair c b' z₁ l₁ d ι D he' hf').2
  have r₀ := (discarded_pair c b' z₀ l₀ d ι D he' hf' ha hb hz₀ hwa hva).1
  have r₁ := (discarded_pair c b' z₁ l₁ d ι D he' hf' ha hb hz₁ hwa hva).2
  have h := D.coherent ι d (Nat.le_of_succ_le ha) (Nat.le_of_succ_le hb)
    hk hτ ht s₁ s₀ r₁ r₀
  unfold D b' at h
  simp only [filled] at h
  rw [collect₁,collect₀,penalty_eq,flatten_overlap,flatten_weight,flatten_weight] at h
  rw [add_comm (∑ o, ∑ i, ∑ j, ‖w0 (F c ι A B b.family z₀ l₀) W V o i j‖^2)]
  exact h

end

end QuantumSwitch.Paper.Lower.Pattern
