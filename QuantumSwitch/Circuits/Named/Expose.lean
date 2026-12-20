import QuantumSwitch.Circuits.Named.Records

/-!
# Explicit next-name register

In the exposed instrument the first register contains the classical
outcome. The second register is the direct sum of the possible quantum
outputs. We verify diagonal recovery and cross-block vanishing with an
arbitrary entangled reference.
-/

open QIT Matrix
noncomputable section
namespace QuantumSwitch.Instrument

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X : Register} (Y : ι → Register)

abbrev recorded := Register.of (ι × Named.store Y)

def inclusion (i : ι) : Matrix (recorded Y) (Y i) ℂ :=
  Matrix.of fun x t => if (i,(⟨i,t⟩ : Named.store Y)) = x then 1 else 0

theorem inclusion_gram (i : ι) :
    (inclusion Y i)ᴴ * inclusion Y i = 1 := by
  ext x y
  simp [Matrix.mul_apply, inclusion, Matrix.one_apply, eq_comm]

def register (i : ι) : MatrixMap (Y i) (recorded Y) :=
  MatrixMap.ofKraus (fun _ : Unit => inclusion Y i)

theorem register_apply (i : ι) (ρ : CMatrix (Y i)) :
    register Y i ρ = inclusion Y i * ρ * (inclusion Y i)ᴴ := by
  simp [register, MatrixMap.ofKraus]

theorem register_tp (i : ι) : MatrixMap.IsTracePreserving (register Y i) := by
  intro ρ
  rw [register_apply, Matrix.trace_mul_cycle, inclusion_gram, Matrix.one_mul]

theorem register_cp (i : ι) : MatrixMap.IsCompletelyPositive (register Y i) :=
  MatrixMap.ofKraus_completelyPositive _

theorem register_entry (i : ι) (ρ : CMatrix (Y i)) (x y : Y i) :
    register Y i ρ (i,⟨i,x⟩) (i,⟨i,y⟩) = ρ x y := by
  rw [register_apply]
  simp [Matrix.mul_apply, inclusion]

theorem register_out (i : ι) (ρ : CMatrix (Y i)) (x y : recorded Y)
    (h : i ≠ x.1 ∨ i ≠ y.1) : register Y i ρ x y = 0 := by
  rw [register_apply]
  rcases x with ⟨a,x⟩
  rcases y with ⟨b,y⟩
  change i ≠ a ∨ i ≠ b at h
  rcases h with h | h <;> simp [Matrix.mul_apply, inclusion, h]

variable {Y} (M : Instrument X Y)

/-- The exposed block-diagonal channel in S1.B. -/
def expose : Channel X (recorded Y) where
  map := ∑ i, (register Y i).comp (M.op i)
  completelyPositive := Circuit.cp_sum _ fun i =>
    MatrixMap.isCompletelyPositive_comp _ _ (register_cp Y i) (M.cp i)
  tracePreserving := by
    intro ρ
    rw [LinearMap.sum_apply, Matrix.trace_sum]
    exact (Finset.sum_congr rfl fun i _ => register_tp Y i (M.op i ρ)).trans (M.total ρ)
  mapsPositive := MatrixMap.isCompletelyPositive_mapsPositive _
    (Circuit.cp_sum _ fun i =>
      MatrixMap.isCompletelyPositive_comp _ _ (register_cp Y i) (M.cp i))

theorem expose_entry (i : ι) (ρ : CMatrix X) (x y : Y i) :
    M.expose.map ρ (i,⟨i,x⟩) (i,⟨i,y⟩) = M.op i ρ x y := by
  simp only [expose, LinearMap.sum_apply, LinearMap.comp_apply, Matrix.sum_apply]
  rw [Finset.sum_eq_single i]
  · exact register_entry Y i _ _ _
  · exact fun j _ hj => register_out Y j _ _ _ (.inl hj)
  · simp

theorem expose_cross {i j : ι} (h : i ≠ j) (ρ : CMatrix X) (x y : Named.store Y) :
    M.expose.map ρ (i,x) (j,y) = 0 := by
  simp only [expose, LinearMap.sum_apply, LinearMap.comp_apply, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun a _ => register_out Y a _ _ _ ?_
  by_cases e : a = i
  · exact .inr (e.symm ▸ h)
  · exact .inl e

theorem expose_diagonal_reference (R : Register) (ρ : CMatrix (X × R)) (i : ι)
    (x y : Y i) (r s : R) :
    Circuit.extend R M.expose.map ρ ((i,⟨i,x⟩),r) ((i,⟨i,y⟩),s) =
      Circuit.extend R (M.op i) ρ (x,r) (y,s) := by
  rw [Circuit.extend_apply, Circuit.extend_apply]
  exact M.expose_entry i _ x y

theorem expose_cross_reference (R : Register) (ρ : CMatrix (X × R)) {i j : ι} (h : i ≠ j)
    (x y : Named.store Y) (r s : R) :
    Circuit.extend R M.expose.map ρ ((i,x),r) ((j,y),s) = 0 := by
  rw [Circuit.extend_apply]
  exact M.expose_cross h _ x y

end QuantumSwitch.Instrument
