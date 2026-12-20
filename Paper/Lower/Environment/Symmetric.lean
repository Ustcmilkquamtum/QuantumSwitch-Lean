import Paper.Lower.Environment.Symmetry

/-!
# Symmetric projection and its exact rank upper bound
-/

namespace QuantumSwitch.Paper.Lower.Environment

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open scoped ComplexConjugate

noncomputable section

open Young Young.Orbit Equiv

variable {k : ℕ} {R : Type} [Fintype R] [DecidableEq R]

def symTest (R : Type) [Fintype R] [DecidableEq R] (k : ℕ) : CMatrix (Words k R) :=
  (Fintype.card (Perm (Fin k)) : ℂ)⁻¹ • ∑ g, wires R k g

theorem sym_left (g : Perm (Fin k)) : wires R k g * symTest R k = symTest R k := by
  rw [symTest,Matrix.mul_smul,Matrix.mul_sum]
  congr 1
  simp only [← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft g) (wires R k)

theorem sym_adj (R : Type) [Fintype R] [DecidableEq R] (k : ℕ) :
    (symTest R k)ᴴ = symTest R k := by
  rw [symTest, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [Complex.star_def, map_inv₀, map_natCast, wires_unitary R k _]
  exact congrArg (fun x => (Fintype.card (Perm (Fin k)) : ℂ)⁻¹ • x)
    (Equiv.sum_comp (Equiv.inv (Perm (Fin k))) (wires R k))

theorem symmetric_fixed {v : Words k R → ℂ}
    (hv : SymmetricOn (wires R k) 1 Finset.univ v) (g : Perm (Fin k)) :
    wires R k g *ᵥ v = v := by
  induction g using Perm.swap_induction_on with
  | one => rw [map_one, Matrix.one_mulVec]
  | swap_mul g i j h ih =>
    rw [map_mul, ← Matrix.mulVec_mulVec, ih]
    simpa only [Young.S, one_smul] using hv i (Finset.mem_univ _) j (Finset.mem_univ _) h

theorem sym_fixed {v : Words k R → ℂ} (hv : SymmetricOn (wires R k) 1 Finset.univ v) :
    symTest R k *ᵥ v = v := by
  have hn : (Fintype.card (Perm (Fin k)) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [symTest, Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp only [symmetric_fixed hv, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ hn, one_smul]

theorem sym_test (R : Type) [Fintype R] [DecidableEq R] (k : ℕ) :
    Tests 1 Finset.univ (symTest R k) := by
  have hi (v : Words k R → ℂ) :
      SymmetricOn (wires R k) 1 Finset.univ (symTest R k *ᵥ v) := by
    intro i _ j _ _
    rw [Young.S, Matrix.mulVec_mulVec, sym_left, one_smul]
  refine ⟨⟨sym_adj R k,?_⟩,hi,fun _ => sym_fixed⟩
  exact matrix_ext fun v => by rw [← Matrix.mulVec_mulVec, sym_fixed (hi v)]

def symRank (R : Type) [Fintype R] [DecidableEq R] (k : ℕ) :=
  Module.finrank ℂ (LinearMap.range (symTest R k).toLin')

theorem sym_trace (R : Type) [Fintype R] [DecidableEq R] (k : ℕ) :
    (symTest R k).trace = (symRank R k : ℂ) :=
  trace_projection (sym_test R k).sq

theorem sym_rank (R : Type) [Fintype R] [DecidableEq R] (k : ℕ) :
    symRank R k ≤ (Fintype.card R + k - 1).choose k := by
  have he : LinearMap.range (symTest R k).toLin' ≤ symmetrySpan (wires R k) 1 k := by
    rintro _ ⟨v,rfl⟩
    exact Submodule.subset_span ⟨Finset.univ,by simp,(sym_test R k).image v⟩
  refine (Submodule.finrank_mono he).trans ?_
  simpa using span_dimension R k k

end

end QuantumSwitch.Paper.Lower.Environment
