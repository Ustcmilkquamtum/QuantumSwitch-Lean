import QuantumSwitch.Circuits.Basic

/-!
# Multilinearity of the physical map in the named slots

The homogeneous promise on the unknown channels is imposed only after
evaluating the independently filled circuit. This distinction is needed in
the coefficient extraction in Supplemental Material S2.B.
-/

open QIT
noncomputable section
namespace QuantumSwitch.Circuit

variable {S : Type} [DecidableEq S] {p : S → Ports}
variable {X Y : Register} {Ω : Finset S}

theorem run_update_outside (c : Circuit p X Y Ω) (s : S) (hs : s ∉ Ω)
    (F : Filling p) (A : MatrixMap (p s).input (p s).output) :
    c.run (Function.update F s A) = c.run F := by
  apply run_congr
  intro i hi
  exact Function.update_of_ne (show i ≠ s from fun e => hs (e ▸ hi)) _ _

theorem kron_add_smul_left {a b r : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype r] [DecidableEq r]
    (A B : MatrixMap a b) (D : MatrixMap r r) (z : ℂ) :
    MatrixMap.kron (A + z • B) D = MatrixMap.kron A D + z • MatrixMap.kron B D := by
  apply MatrixMap.choi_inj
  ext ⟨⟨i,j⟩,x,y⟩ ⟨⟨k,l⟩,v,w⟩
  simp only [MatrixMap.choi, single_prod_eq_kronecker_single, LinearMap.add_apply,
    LinearMap.smul_apply, MatrixMap.kron_apply_kronecker,
    Matrix.add_apply, Matrix.smul_apply]
  simp [Matrix.kronecker, add_mul, mul_assoc]

theorem run_update_add_smul (c : Circuit p X Y Ω) (s : S) (hs : s ∈ Ω)
    (F : Filling p) (A B : MatrixMap (p s).input (p s).output) (z : ℂ) :
    c.run (Function.update F s (A + z • B)) =
      c.run (Function.update F s A) + z • c.run (Function.update F s B) := by
  induction c with
  | finish E => simp at hs
  | query t ht R next ih =>
    rcases Finset.mem_insert.mp hs with rfl | hin
    · simp only [run, run_update_outside next _ ht, Function.update_self,
        kron_add_smul_left, LinearMap.comp_add, LinearMap.comp_smul]
    · have hn : t ≠ s := fun e => ht (e.symm ▸ hin)
      simp only [run, Function.update_of_ne hn, ih hin, LinearMap.add_comp, LinearMap.smul_comp]
  | branch M next ih =>
    simp only [run, fun i => ih i hs, LinearMap.add_comp, LinearMap.smul_comp,
      Finset.sum_add_distrib, Finset.smul_sum]

end QuantumSwitch.Circuit
