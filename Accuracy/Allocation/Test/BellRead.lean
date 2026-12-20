import Accuracy.Allocation.Test.Opened
import Accuracy.Allocation.Test.MarkedClose

/-! # Reading the response to the coherent pair of Bell inputs -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {p : ℝ} {Z : CMatrix (Pair I)}

def phi (C : Layout I T) (d : Color) : Matrix T.controlled I ℂ :=
  Matrix.of fun x i => if x = ((0:Fin 2),C.D d i) then bellScale I else 0

def tags (C : Layout I T) : Matrix T.controlled (Color × I) ℂ :=
  Matrix.of fun x z => bitScale * phi C z.1 x z.2

def indexF (C : Layout I T) (y : Pair I) : I × T.controlled := (y.1,(0,C.F y.2))

def indexTag (C : Layout I T) (d : Color) (y : Pair I) :
    (Color × I) × T.controlled := ((d,y.1),(0,C.F y.2))

def wave (C : Layout I T) (d : Color) (V : CMatrix T.controlled) : Ket (Pair I) :=
  Matrix.of fun y _ => bellScale I * V (0,C.F y.2) (0,C.D d y.1)

omit [DecidableEq I] in
theorem phi_mass [Nonempty I] (C : Layout I T) (d : Color) : mass (phi C d) = 1 := by
  rw [mass_abs,Fintype.sum_prod_type,sum_comm]
  have h (i : I) : ∑ x, ‖phi C d x i‖^2 = (Fintype.card I : ℝ)⁻¹ := by
    rw [sum_eq_single ((0:Fin 2),C.D d i)]
    · simp [phi,bell_norm]
    · intro x _ hx
      simp [phi,hx]
    · simp
  simp [h]

omit [DecidableEq I] in
theorem tags_mass [Nonempty I] (C : Layout I T) : mass (tags C) = 1 := by
  have h (d : Color) : ∑ x, ∑ i, ‖phi C d x i‖^2 = 1 := by
    simpa only [mass_abs,Fintype.sum_prod_type] using phi_mass C d
  have hb : ‖bitScale‖^2 = (2:ℝ)⁻¹ := by simpa using (bell_norm (I := Fin 2))
  rw [mass_abs,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,tags,Matrix.of_apply,Fin.sum_univ_two,norm_mul,
    mul_pow,hb,sum_add_distrib,← mul_sum]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two] at h
  rw [h,h]
  norm_num

omit [Fintype I] [DecidableEq I] in
theorem index_inj (C : Layout I T) : Function.Injective (indexF C) := by
  rintro ⟨i,u⟩ ⟨j,v⟩
  simp [indexF,Layout.F]

omit [Fintype I] [DecidableEq I] in
theorem tag_inj (C : Layout I T) (d : Color) : Function.Injective (indexTag C d) := by
  rintro ⟨i,u⟩ ⟨j,v⟩
  simp [indexTag,Layout.F]

omit [DecidableEq I] in
theorem phi_entry (C : Layout I T) (d : Color) (V : CMatrix T.controlled)
    (y : Pair I) :
    (V * phi C d) (0,C.F y.2) y.1 = wave C d V y () := by
  simp [Matrix.mul_apply,phi,wave,mul_comm]

theorem wave_read (C : Layout I T) (d : Color) (V : CMatrix T.controlled) :
    read (indexF C) * col (V * phi C d) = wave C d V := by
  ext y ⟨⟩
  rw [read_eval]
  exact phi_entry _ _ _ _

omit [DecidableEq I] in
theorem tags_entry (C : Layout I T) (d : Color) (V : CMatrix T.controlled)
    (y : Pair I) :
    (V * tags C) (0,C.F y.2) (d,y.1) = bitScale * wave C d V y () := by
  rw [← phi_entry]
  simp only [Matrix.mul_apply,tags,Matrix.of_apply,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end QuantumSwitch.Accuracy.Allocation.Test
