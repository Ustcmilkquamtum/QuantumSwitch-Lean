import Accuracy.Lower.Past.Slice

/-!
# The fresh replacement output is maximally mixed relative to the recorded past
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

variable {k r n : ℕ} [NeZero k] (G : Experiment k r n)

theorem slot_replace (s : Fin n) (x y : Fin k) :
    G.run.family s (replace,x,y) =
      labelGate G.P (side G.D s) true ⊗ₖ
        ((G.N.η.root : ℂ) • (bell k • Matrix.single y x (1 : ℂ))) := by
  have hs : s ∈ sites G.D (side G.D s) := mem_sites.mpr rfl
  rw [G.family hs,Branches.kraus,gate_tensor]
  change labelGate G.P (side G.D s) true ⊗ₖ G.N.operation (G.data (side G.D s)) (replace,x,y) = _
  rw [G.N.replace_op]

theorem step_pair (s : Fin n) (x x' y y' : Fin k) :
    (G.run.family s (replace,x,y))ᴴ * G.run.family s (replace,x',y') =
      if y = y' then (G.run.family s (replace,x,0))ᴴ * G.run.family s (replace,x',0)
      else 0 := by
  simp only [slot_replace,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_single,star_one,
    Matrix.mul_smul,Matrix.smul_mul]
  by_cases h : y = y'
  · subst y'
    simp only [Matrix.single_mul_single_same,ite_true]
  · rw [ite_eq_right h,Matrix.single_mul_single_of_ne _ _ _ _ h]
    simp

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
