import Paper.Lower.Flags.Probability
import QuantumSwitch.Circuits.Multilinear

/-!
# Multilinearity of a purified comb in independently filled memoryless channels
-/

namespace QuantumSwitch.Paper.Lower.Flags

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Haar (bvalue)
open scoped ComplexConjugate

noncomputable section

variable {n : ℕ} {T X Y : Register}

theorem run_affine (c : Comb T X Y n) (U : Fin n → MatrixMap T T)
    (p : Fin n) (A B : MatrixMap T T) (z : ℂ) :
    c.run (update U p (A + z • B)) =
      c.run (update U p A) + z • c.run (update U p B) := by
  induction c with
  | finish => exact Fin.elim0 p
  | @step X Y n R V hV next ih =>
    cases p using Fin.cases with
    | zero =>
      simp only [Comb.run,update_of_ne (Fin.succ_ne_zero _),update_self,
        Circuit.kron_add_smul_left,LinearMap.comp_add,LinearMap.comp_smul,
        LinearMap.add_comp,LinearMap.smul_comp]
    | succ p =>
      have hh (D : MatrixMap T T) :
          (fun j : Fin n => update U p.succ D j.succ) = update (fun j => U j.succ) p D := by
        funext j
        by_cases h : j = p <;> simp [h]
      simp only [Comb.run,hh,update_of_ne (Fin.succ_ne_zero _).symm, ih,
        LinearMap.add_comp,LinearMap.smul_comp]

def linear (c : Comb T X Y n) :
    MultilinearMap ℂ (fun _ : Fin n => MatrixMap T T) (MatrixMap X Y) where
  toFun := c.run
  map_update_add' := by
    let de : DecidableEq (Fin n) := inferInstance
    intro d U p A B
    have hd : d = de := Subsingleton.elim _ _
    subst d
    simpa using run_affine c U p A B 1
  map_update_smul' := by
    let de : DecidableEq (Fin n) := inferInstance
    intro d U p z A
    have hd : d = de := Subsingleton.elim _ _
    subst d
    have h : c.run (update U p 0) = 0 := by
      have hx := run_affine c U p 0 0 1
      simpa using hx.symm
    simpa [h] using run_affine c U p 0 A z

def mixMap (η : ℝ) (D A : MatrixMap T T) :=
  (η : ℂ) • D + ((1-η : ℝ) : ℂ) • A

theorem run_average (c : Comb T X Y n) (η : ℝ) (D A : Fin n → MatrixMap T T) :
    c.run (fun i => mixMap η (D i) (A i)) =
      ∑ s : Finset (Fin n), (prob η s : ℂ) • c.run (s.piecewise D A) := by
  let x : Fin n → ℂ := fun _ => η
  let y : Fin n → ℂ := fun _ => ((1-η : ℝ) : ℂ)
  let U := fun i => x i • D i
  let V := fun i => y i • A i
  change linear c (U+V) = _
  rw [MultilinearMap.map_add_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs : s.piecewise U V = fun i => s.piecewise x y i • s.piecewise D A i := by
    funext i
    by_cases hi : i ∈ s <;> simp [hi,U,V]
  rw [hs,MultilinearMap.map_smul_univ,Finset.prod_piecewise]
  have he : (∏ i ∈ Finset.univ ∩ s, x i) * (∏ i ∈ Finset.univ \ s, y i) =
      (prob η s : ℂ) := by
    simp [x,y,prob,Finset.card_sdiff_of_subset (Finset.subset_univ s)]
  rw [he]
  rfl

end

end QuantumSwitch.Paper.Lower.Flags
