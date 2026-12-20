import Paper.Lower.Flags.Noise

/-!
# Physical expansion of a comb with independent replacement channels
-/

namespace QuantumSwitch.Paper.Lower.Flags

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Haar (bvalue)
open scoped ComplexConjugate

noncomputable section

variable {n : ℕ} {T X Y : Register} [Nonempty T] {R : Type} [Fintype R]
  (c : Comb T X Y n) (ι : R ↪ T × T) (A B : Finset (Fin n)) (W V : Matrix (T × R) T ℂ)

omit [Nonempty T] in
theorem embed_map (F : R → CMatrix T) :
    MatrixMap.ofKraus (Environment.embed ι F) = MatrixMap.ofKraus F := by
  apply LinearMap.ext
  intro X
  exact Environment.embed_sum ι F (fun _ M => M * X * Mᴴ) (by simp)

theorem split_fill (h : A ∪ B = Finset.univ) (s : Finset (Fin n)) :
    s.piecewise (fun _ => MatrixMap.ofKraus (replaced T))
      (fun i => if i ∈ A then MatrixMap.ofKraus (block W) else MatrixMap.ofKraus (block V)) =
    (fun i => MatrixMap.ofKraus (filling ι (A \ s) (B \ s) (all T n).family W V i)) := by
  funext i
  by_cases hs : i ∈ s
  · simp [hs,filling,all]
  by_cases ha : i ∈ A
  · simp [hs,filling,ha,embed_map]
  have hb : i ∈ B := (Finset.mem_union.mp (h.symm ▸ Finset.mem_univ i : i ∈ A ∪ B)).resolve_left ha
  simp [hs,filling,ha,hb,embed_map]

theorem ensemble (h : A ∪ B = Finset.univ)
    (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1)
    (η : ℝ) (h₀ : 0 ≤ η) (h₁ : η ≤ 1) :
    c.run (fun i => if i ∈ A then (mixed η h₀ h₁ W hw).map else (mixed η h₀ h₁ V hv).map) =
    ∑ s : Finset (Fin n), (prob η s : ℂ) •
      c.run (fun i => MatrixMap.ofKraus (filling ι (A \ s) (B \ s) (all T n).family W V i)) := by
  have he := run_average c η (fun _ => MatrixMap.ofKraus (replaced T))
    (fun i => if i ∈ A then MatrixMap.ofKraus (block W) else MatrixMap.ofKraus (block V))
  simp only [split_fill ι A B W V h] at he
  refine Eq.trans ?_ he
  apply congrArg c.run
  funext i
  split <;> rfl

end

end QuantumSwitch.Paper.Lower.Flags
