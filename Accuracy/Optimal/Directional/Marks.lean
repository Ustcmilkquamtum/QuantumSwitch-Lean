import Accuracy.Optimal.Directional.Envelope

/-!
# The positive Bell count and the signed transfer

The independent index of `Fin k` is the designated register D. A matching
test has the indicated group flag and Y index. The X index supplies a
component of the chosen direction. The D,Y Bell projector has coefficient
1/k. The marker `none` for an unreleased site gives zero.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

def letter (c : Bit) (x : Fin k → ℂ) (i : Fin k) : Release k → ℂ
  | none => 0
  | some (g,a,r) => if (g,r) = (c,i) then x a else 0

/-- Sum of |c⟩⟨d| ⊗ |x⟩⟨v| ⊗ Φ over the released sites. -/
def C (n : ℕ) (c d : Bit) (x v : Fin k → ℂ) : CMatrix (Tape k n × Fin k) :=
  Matrix.of fun (r,i) (s,j) => (k:ℂ)⁻¹ * ∑ m : Fin n,
    letter c x i (r m) * conj (letter d v j (s m)) *
      (if ∀ t, t ≠ m → r t = s t then 1 else 0)

/-- Sum of |d⟩⟨d| ⊗ |v⟩⟨v| ⊗ Φ over the released sites. -/
def B (n : ℕ) (d : Bit) (v : Fin k → ℂ) := C n d d v v

theorem C_adjoint (n : ℕ) (c d : Bit) (x v : Fin k → ℂ) :
    (C n c d x v)ᴴ = C n d c v x := by
  ext ⟨r,i⟩ ⟨s,j⟩
  simp only [Matrix.conjTranspose_apply,C,Matrix.of_apply,← starRingEnd_apply,
    map_mul,map_sum,map_inv₀,map_natCast,apply_ite, map_one,map_zero,
    Complex.conj_conj]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_comm (conj _)]
  have h : (∀ t, t ≠ m → s t = r t) ↔ (∀ t, t ≠ m → r t = s t) :=
    ⟨fun h t ht => (h t ht).symm,fun h t ht => (h t ht).symm⟩
  rw [if_congr h rfl rfl]

theorem letter_embed (a : Axes k) (c : Bit) (i : Fin k) (r : Release k) :
    letter c (a.dir c) i r = a.embed r (c,i) := by
  rcases r with _|⟨g,b,j⟩
  · rfl
  by_cases h : g = c <;> simp [letter,Axes.embed,h]

theorem C_mark (n : ℕ) (a : Axes k) (c d : Bit) :
    C n c d (a.dir c) (a.dir d) = signedMark n a c d := by
  ext ⟨r,i⟩ ⟨s,j⟩
  simp [C,signedMark,Matrix.sum_apply,Matrix.kroneckerMap_apply,Matrix.single_apply,
    ite_and,mul_ite,collectiveOp,atSite_entry,letter_embed,Axes.unitOp_entry]

theorem C_axes {x v : Fin k → ℂ} (n : ℕ) {c d : Bit}
    (h : c ≠ d) (hx : weight x = 1) (hv : weight v = 1) :
    C n c d x v = signedMark n (linkAxes c hx hv) c d := by
  rw [← C_mark]
  simp [linkAxes,h.symm]

theorem B_axes {v : Fin k → ℂ} (n : ℕ) (d : Bit) (hv : weight v = 1) :
    B n d v = signedMark n (linkAxes d hv hv) d d := by
  rw [← C_mark]
  simp [linkAxes,B]

theorem B_nonneg [NeZero k] (n : ℕ) (d : Bit) {v : Fin k → ℂ} (hv : weight v = 1) :
    0 ≤ B n d v := by
  rw [B_axes n d hv]
  exact positive_mark _ _ _

end QuantumSwitch.Accuracy.Optimal.Directional
