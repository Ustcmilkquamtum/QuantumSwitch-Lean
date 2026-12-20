import QuantumSwitch.Stinespring.ProgramProduct

/-!
# Kraus amplitudes of a mixed program

Columns of any factor V with VV† = σ purify the program. Leaving this
purifying register untouched gives one additional Kraus label, shared
by the two control branches.
-/

namespace QuantumSwitch.ProgrammedSwitch

open QIT Matrix Wires
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

noncomputable section

variable {T W H I : Type} [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]
  [Fintype H] [DecidableEq H] [Fintype I]

def insert (T : Type) [DecidableEq T] (v : H → ℂ) : Matrix (T × H) T ℂ :=
  Matrix.of fun p x => if p.1 = x then v p.2 else 0

omit [DecidableEq H] [Fintype H] in
theorem mul_insert (v : H → ℂ) (X : CMatrix T) (x y : T) (g h : H) :
    (insert T v * X * (insert T v)ᴴ) (x,g) (y,h) = X x y * (v g * star (v h)) := by
  simp [insert, Matrix.mul_apply, Matrix.conjTranspose_apply, apply_ite (starRingEnd ℂ)]
  ring

theorem factor (σ : State H) : ∃ V : CMatrix H, V * Vᴴ = σ.matrix := by
  obtain ⟨S,hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp σ.pos.nonneg
  exact ⟨Sᴴ,by rw [Matrix.conjTranspose_conjTranspose]; exact hS.symm⟩

theorem append_kraus (σ : State H) (V : CMatrix H) (hV : V * Vᴴ = σ.matrix) :
    (Program.append T σ).map =
      MatrixMap.ofKraus (fun j => insert T (V.col j)) := by
  apply LinearMap.ext
  intro X
  rw [Program.append_map, ← hV]
  ext ⟨x,g⟩ ⟨y,h⟩
  change X x y * (V * Vᴴ) g h = _
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, mul_insert]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Matrix.col_apply]

theorem decode_kraus (read : Channel (T × H) W) {K : I → Matrix W (T × H) ℂ}
    (hK : read.map = MatrixMap.ofKraus K) (σ : State H)
    (V : CMatrix H) (hV : V * Vᴴ = σ.matrix) :
    (Program.decode read σ).map =
      MatrixMap.ofKraus (fun p : H × I => K p.2 * insert T (V.col p.1)) := by
  change read.map.comp (Program.append T σ).map = _
  rw [hK, append_kraus σ V hV, MatrixMap.ofKraus_comp_ofKraus]

end

end QuantumSwitch.ProgrammedSwitch
