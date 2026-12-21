import Accuracy.Optimal.Shared.BPrice.Filter

/-! # Positive block forms via explicit Gram factors -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.BPrice
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

variable {X Y : Type} [Fintype X] [Fintype Y]

def Gram (L : Fin k → Fin k → CMatrix X) : Prop :=
  ∃ Z : Type, ∃ _ : Fintype Z, ∃ A : Fin k → Matrix Z X ℂ,
    ∀ i j, (A i)ᴴ * A j = L i j

namespace Gram
variable {L : Fin k → Fin k → CMatrix X}

theorem positive (h : Gram L) : nonneg L := by
  obtain ⟨Z,_,A,ha⟩ := h
  intro v
  rw [testLine_gram A ha]
  exact weight_nonneg _

theorem basic [NeZero k] :
    Gram (fun i j : Fin k => columnUnit (i,j)) :=
  ⟨Fin k,inferInstance,fun i => columnUnit (0,i),by simp [col_adj,col_mul]⟩

omit [Fintype Y] in
theorem pull (h : Gram L) (W : Matrix X Y ℂ) :
    Gram (fun i j => Wᴴ * L i j * W) := by
  obtain ⟨Z,_,A,ha⟩ := h
  refine ⟨Z,inferInstance,fun i => A i * W,fun i j => ?_⟩
  rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Wᴴ,ha]

omit [Fintype X] in
theorem left [DecidableEq Y] (h : Gram L) :
    Gram (fun i j => (1 : CMatrix Y) ⊗ₖ L i j) := by
  obtain ⟨Z,_,A,ha⟩ := h
  refine ⟨Y × Z,inferInstance,fun i => (1 : CMatrix Y) ⊗ₖ A i,fun i j => ?_⟩
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,ha]

omit [Fintype X] in
theorem right [DecidableEq Y] (h : Gram L) :
    Gram (fun i j => L i j ⊗ₖ (1 : CMatrix Y)) := by
  obtain ⟨Z,_,A,ha⟩ := h
  refine ⟨Z × Y,inferInstance,fun i => A i ⊗ₖ (1 : CMatrix Y),fun i j => ?_⟩
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,ha]

omit [Fintype X] in
theorem slot [DecidableEq Y] (h : Gram L) (t : Y) :
    Gram (fun i j => L i j ⊗ₖ Matrix.single t t (1:ℂ)) := by
  obtain ⟨Z,_,A,ha⟩ := h
  refine ⟨Z × Y,inferInstance,fun i => A i ⊗ₖ Matrix.single t t (1:ℂ),fun i j => ?_⟩
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,ha]
  simp

theorem reset [NeZero k] [NeZero K] {L : Fin k → Fin k → CMatrix (Code k K)}
    (h : Gram L) : Gram (fun i j => resetLaw (L i j)) := by
  obtain ⟨Z,_,A,ha⟩ := h
  refine ⟨Reset k K × Z,inferInstance,fun i => Iso.expose (fun f => A i * retract f),
    fun i j => ?_⟩
  rw [Iso.expose_gram]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (retract f)ᴴ,ha]

def gate (K : ℕ) (b e : Bit) : Matrix (Tag K × Fin k) (Code k K) ℂ :=
  Matrix.of fun x y => if (x.1,b,e,x.2) = y then 1 else 0

theorem bridge (K : ℕ) (b e : Bit) (M : CMatrix (Fin k)) :
    (gate (k:=k) K b e)ᴴ * ((1 : CMatrix (Tag K)) ⊗ₖ M) * gate K b e =
      Precision.boost b e e (fun _ => M) := by
  ext ⟨a,s,g,x⟩ ⟨d,t,r,y⟩
  simp [gate,Precision.boost,atGroup,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    ite_and,apply_ite star,ite_mul,mul_ite,Finset.sum_ite_irrel]
  grind

theorem code {L : Fin k → Fin k → CMatrix (Fin k)} (K : ℕ)
    (b e : Bit) (h : Gram L) : Gram (fun i j => Precision.boost b e e (fun _ : Tag K => L i j)) := by
  simpa only [bridge] using (h.left (Y:=Tag K)).pull (gate K b e)

end Gram

end QuantumSwitch.Accuracy.Optimal.Shared.BPrice
