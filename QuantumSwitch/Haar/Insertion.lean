import QuantumSwitch.Haar.Coefficients
import QuantumSwitch.Young.Branch

/-! # Column insertion and the one-box rule on polynomials -/

open Finset MvPolynomial Equiv Matrix
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} {n : ℕ} [Fintype K] [DecidableEq K]

def appendLetter (n : ℕ) (i : K) : Matrix (Words (n+1) K) (Words n K) ℂ :=
  fun b c => if b = Fin.snoc c i then 1 else 0

theorem append_natural (i : K) (g : Perm (Fin n)) :
    Young.wires K (n+1) (Young.fixLast n g) * appendLetter n i =
      appendLetter n i * Young.wires K n g := by
  ext b c
  have he : b ∘ Young.fixLast n g = Fin.snoc c i ↔ b = Fin.snoc (c ∘ g.symm) i := by
    constructor
    · intro h
      funext r
      induction r using Fin.lastCases with
      | last => simpa using congrFun h (Fin.last n)
      | cast r => simpa using congrFun h (g.symm r).castSucc
    · rintro rfl
      funext r
      induction r using Fin.lastCases with
      | last => simp
      | cast r => simp
  change (Young.wires K (n+1) (Young.fixLast n g) *ᵥ (fun a => appendLetter n i a c)) b = _
  rw [Young.wires_mul,Matrix.mul_apply]
  simp only [appendLetter,he,Young.wires_apply,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,ite_true]

theorem append_zero (i : K) {μ ν : YoungDiagram} (hb : ¬Young.Branch μ ν) :
    Young.schur K (n+1) ν * appendLetter n i * Young.schur K n μ = 0 :=
  Young.map_orthogonal (Young.wires_unitary K (n+1)) μ ν (Young.wires_unitary K n)
    (appendLetter n i) (append_natural i) hb

theorem monC_append (a : Fin n → E) (x : E) (i : K) (c : Words n K → ℂ) :
    monC (Fin.snoc a x) (appendLetter n i *ᵥ c) = X (x,i) * monC a c := by
  rw [monC_apply,monC_apply,mul_sum]
  simp only [mulVec,dotProduct,appendLetter,ite_mul,one_mul,zero_mul,Finset.sum_smul,
    ite_smul,zero_smul]
  rw [sum_comm]
  simp only [sum_ite_eq',mem_univ,ite_true,mon_last,mul_smul_comm]

theorem one_box (a : Fin n → E) (x : E) (i : K) (μ : YoungDiagram) (c : Words n K → ℂ) :
    X (x,i) * monC a (Young.schur K n μ *ᵥ c) =
      ∑ ν ∈ Young.shapes (n+1),
        monC (Fin.snoc a x) (Young.schur K (n+1) ν *ᵥ
          (appendLetter n i *ᵥ (Young.schur K n μ *ᵥ c))) := by
  rw [← monC_append, ← map_sum, ← sum_mulVec, Young.schur_sum,one_mulVec]

theorem branch_band {b c : ℤ} {μ ν : YoungDiagram} (hm : μ ∈ Young.shapes n)
    (hb : Young.total μ = b) (hc : Young.total ν = c) (h : Young.Branch μ ν) :
    |c - b| ≤ (n : ℤ) := by
  obtain ⟨p,hp⟩ := h
  rw [← hc,← hb,hp.total,add_sub_cancel_left,abs_le]
  have h₁ := hp.bounds
  have h₂ := Young.colLen_le μ 0
  have h₃ := Young.rowLen_le μ 0
  rw [Young.mem_shapes] at hm
  omega

end QuantumSwitch.Haar
