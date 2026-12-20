import Accuracy.Lower.FlagWindow.Window

/-!
# Private X records as spectators to the replacement Y tests
-/

namespace QuantumSwitch.Accuracy.Lower.FlagWindow

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Environment
open QuantumSwitch.Young
open scoped Kronecker Matrix.Norms.L2Operator
open scoped ComplexConjugate

noncomputable section

variable {n : ℕ} {T X Y : Register} {K Z D : Type} (c : Comb T X Y n)

/-- The generic flag space is D and K is the alphabet of both the input
stored at replacement and the retained Bell half. -/
def repackEquiv :
    Space c (D × K) (Z × Words n K) ≃ Space c (D × K × K) Z where
  toFun z := (z.1.1, fun i => ((z.2.1 i).1,z.1.2 i,(z.2.1 i).2),z.2.2)
  invFun z := ((z.1,fun i => (z.2.1 i).2.1),fun i => ((z.2.1 i).1,(z.2.1 i).2.2),z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def repack (v : Space c (D × K × K) Z → ℂ) : Space c (D × K) (Z × Words n K) → ℂ :=
  v ∘ repackEquiv c

theorem repack_apply (v : Space c (D × K × K) Z → ℂ) (z : Z) (x : Words n K)
    (h : Fin n → D × K) (y : c.env × Y) :
    repack c v ((z,x),h,y) = v (z,fun i => ((h i).1,x i,(h i).2),y) := rfl

theorem repack_weight [Fintype D] [Fintype K] [Fintype Z] (v : Space c (D × K × K) Z → ℂ) :
    weight (repack c v) = weight v := weight_reindex (repackEquiv c) v

def replaceIndex (repl : D) (K : Type) : K ↪ D × K where
  toFun i := (repl,i)
  inj' _ _ h := congrArg Prod.snd h

/-- The stored input X remains free. The combination is taken only over
the Bell half Y of the replacement. -/
def YBound [Fintype K] (repl : D) (F : D × K × K → CMatrix T) (a : ℝ) : Prop :=
  ∀ u : K → ℂ, weight u ≤ 1 → ∀ v : T → ℂ,
    (∑ x : K, weight ((∑ y, u y • F (repl,x,y)) *ᵥ v)) ≤
      a / Fintype.card K * weight v

end

end QuantumSwitch.Accuracy.Lower.FlagWindow
