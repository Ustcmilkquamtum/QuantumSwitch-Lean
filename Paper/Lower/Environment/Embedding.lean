import Paper.Lower.Reverse.Coordinates
import QuantumSwitch.Channels.Words

/-!
# Embedding an active environment into the common slot-record register
-/

namespace QuantumSwitch.Paper.Lower.Environment

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open scoped ComplexConjugate

noncomputable section

open scoped ComplexOrder

variable {R E H : Type} {s : ℕ}

def words (ι : R ↪ E) (s : ℕ) : Words s R ↪ Words s E where
  toFun x := ι ∘ x
  inj' _ _ h := funext fun i => ι.injective (congrFun h i)

@[simp] theorem words_apply (ι : R ↪ E) (x : Words s R) (i : Fin s) :
    words ι s x i = ι (x i) := rfl

variable [DecidableEq E] (ι : R ↪ E)

def inclusion : Matrix E R ℂ := of fun e r => if e = ι r then 1 else 0

@[simp] theorem inclusion_entry (e : E) (r : R) :
    inclusion ι e r = if e = ι r then 1 else 0 := rfl

theorem inclusion_iso [Fintype E] [DecidableEq R] :
    (inclusion ι)ᴴ * inclusion ι = 1 := by
  ext i j
  simp [Matrix.mul_apply, conjTranspose_apply, one_apply, eq_comm]

variable [Fintype R]

def inflate (M : CMatrix R) : CMatrix E := inclusion ι * M * (inclusion ι)ᴴ

theorem inflate_adjoint (M : CMatrix R) : (inflate ι M)ᴴ = inflate ι Mᴴ := by
  simp [inflate, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem inflate_mul [Fintype E] [DecidableEq R] (M N : CMatrix R) :
    inflate ι (M * N) = inflate ι M * inflate ι N := by
  unfold inflate
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (inclusion ι)ᴴ, inclusion_iso, Matrix.one_mul]

theorem inflate_row [Fintype E] (M : CMatrix R) (x : R) (v : E → ℂ) :
    (inflate ι M *ᵥ v) (ι x) = ∑ y, M x y * v (ι y) := by
  simp only [inflate, ← Matrix.mulVec_mulVec]
  have he : (inclusion ι)ᴴ *ᵥ v = v ∘ ι := by
    funext i
    simp [Matrix.mulVec, dotProduct, ite_mul]
  rw [he]
  classical
  simp [Matrix.mulVec, dotProduct, ι.injective.eq_iff]

theorem inflate_zero {e : E} (he : ∀ i, e ≠ ι i) (M : CMatrix R) (d : E) :
    inflate ι M e d = 0 := by
  simp [inflate, Matrix.mul_apply, he]

theorem inflate_pos [Fintype E] {M : CMatrix R} (h : M.PosSemidef) :
    (inflate ι M).PosSemidef := h.mul_mul_conjTranspose_same _

/-- The unused Kraus coordinates are zero. -/
def embed (A : R → CMatrix H) (e : E) : CMatrix H :=
  ∑ i, if e = ι i then A i else 0

@[simp] theorem embed_in (A : R → CMatrix H) (i : R) : embed ι A (ι i) = A i := by
  classical
  simp [embed, ι.injective.eq_iff]

theorem embed_zero (A : R → CMatrix H) {e : E} (he : ∀ i, e ≠ ι i) :
    embed ι A e = 0 := by
  simp [embed, he]

theorem embed_sum [Fintype E] {W : Type} [AddCommMonoid W] (A : R → CMatrix H)
    (f : E → CMatrix H → W) (h0 : ∀ e, f e 0 = 0) :
    ∑ e, f e (embed ι A e) = ∑ i, f (ι i) (A i) := by
  symm
  refine Fintype.sum_of_injective ι ι.injective _ _ ?_ (fun i => ?_)
  · intro e he
    rw [embed_zero ι A (fun i h => he ⟨i,h.symm⟩), h0]
  · rw [embed_in]

theorem embed_inner [Fintype E] {T : Register} (A : R → CMatrix T) :
    innerStep (embed ι A) (embed ι A) = innerStep A A :=
  embed_sum ι A (fun _ M => Mᴴ * M) (fun _ => by simp)

end

end QuantumSwitch.Paper.Lower.Environment
