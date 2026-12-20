import Accuracy.TwoSidedCorrection.EarlyProgram
import Accuracy.TwoSidedCorrection.ProgramWires
import Accuracy.TwoSidedCorrection.PreparedNumerator

/-!
# Register identifications for the early contraction

The external auxiliary type γ can include the entire late program.
The target-first order of the amplitude is related explicitly to the
single-register order of the Bell contraction in (97).
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Auxiliary Tracial
open scoped Matrix.Norms.L2Operator Kronecker

noncomputable section

variable {n : ℕ} {ι β γ σ r : Type} [Fintype ι] [Fintype β] [Fintype γ] [Fintype σ] [Fintype r]
  [DecidableEq ι] [DecidableEq β] [DecidableEq γ] [DecidableEq σ] [DecidableEq r]

abbrev Early (n : ℕ) (ι β : Type) := Words n (ι × (ι × β))

abbrev Remainder (n : ℕ) (ι β : Type) := Residual (Fin n) (ι × (ι × β))

instance remainderFintype : Fintype (Remainder n ι β) :=
  inferInstanceAs (Fintype (Residual (Fin n) (ι × (ι × β))))

instance remainderDecidable : DecidableEq (Remainder n ι β) :=
  inferInstanceAs (DecidableEq (Residual (Fin n) (ι × (ι × β))))

abbrev Extra (γ σ r : Type) := (γ × σ) × r

def earlyInput (n : ℕ) (ι β γ : Type) :
    (ι × γ × Early n ι β) ≃ ((ι × γ) × Early n ι β) :=
  (Equiv.prodAssoc ι γ (Early n ι β)).symm

def earlyOutput (n : ℕ) (ι β γ : Type) :
    (ι × β × γ × Remainder n ι β) ≃ (Remainder n ι β × (ι × β) × γ) where
  toFun p := (p.2.2.2, (p.1,p.2.1),p.2.2.1)
  invFun p := (p.2.1.1,p.2.1.2,p.2.2,p.1)
  left_inv _ := rfl
  right_inv _ := rfl

def before (ι γ σ r : Type) :
    ((ι × γ × σ) × r) ≃ (ι × Extra γ σ r) where
  toFun p := (p.1.1,p.1.2,p.2)
  invFun p := ((p.1,p.2.1),p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def after (ι β γ σ r : Type) :
    ((ι × (β × γ) × σ) × r) ≃ ((ι × β) × Extra γ σ r) where
  toFun p := ((p.1.1,p.1.2.1.1),(p.1.2.1.2,p.1.2.2),p.2)
  invFun p := ((p.1.1,(p.1.2,p.2.1.1),p.2.1.2),p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def beforeEarly (n : ℕ) (ι β γ σ r : Type) :
    ((ι × (γ × Early n ι β) × σ) × r) ≃ ((ι × Extra γ σ r) × Early n ι β) where
  toFun p := ((p.1.1,(p.1.2.1.1,p.1.2.2),p.2),p.1.2.1.2)
  invFun p := ((p.1.1,(p.1.2.1.1,p.2),p.1.2.1.2),p.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def afterEarly (n : ℕ) (ι β γ σ r : Type) :
    ((ι × (β × γ × Remainder n ι β) × σ) × r) ≃
      (Remainder n ι β × (ι × β) × Extra γ σ r) where
  toFun p := (p.1.2.1.2.2,(p.1.1,p.1.2.1.1),(p.1.2.1.2.1,p.1.2.2),p.2)
  invFun p := ((p.2.1.1,(p.2.1.2,p.2.2.1.1,p.1),p.2.2.1.2),p.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def earlyAverage (n L : ℕ) (ι β γ : Type) [Fintype ι] [Fintype β] [Fintype γ]
    [DecidableEq ι] [DecidableEq β] [DecidableEq γ] :=
  (C n ι (ι × β) γ * earlyCut ι (ι × β) γ n L).submatrix
    (earlyOutput n ι β γ) (earlyInput n ι β γ)

def portAction (β γ r : Type) [DecidableEq β] [DecidableEq γ] [DecidableEq r] (H : Blocks ι σ) :=
  (correction (β × γ) r H).submatrix (after ι β γ σ r).symm (after ι β γ σ r).symm

theorem earlyAverage_norm [Nonempty ι] {L : ℕ} (hL : 0 < L) (hn : n = earlyCount (Fintype.card ι) L) :
    ‖earlyAverage n L ι β γ‖ ≤ 6 := by
  refine (norm_submatrix_le _ (earlyOutput n ι β γ).injective
    (earlyInput n ι β γ).injective).trans ?_
  have h := earlyCut_le (β := ι × β) (σ := γ) hL hn
  nlinarith only [h]

omit [Fintype ι] [Fintype β] [Fintype γ] [Fintype σ] [Fintype r] [DecidableEq ι]
    [DecidableEq β] in
theorem withPorts_parallel (V : Matrix (ι × β) ι ℂ) :
    withPorts σ r (parallel γ V) =
      (V ⊗ₖ (1 : Matrix (Extra γ σ r) (Extra γ σ r) ℂ)).submatrix
        (after ι β γ σ r) (before ι γ σ r) := by
  ext ⟨⟨i,⟨b,a⟩,s⟩,x⟩ ⟨⟨j,c,t⟩,y⟩
  simp [withPorts, liftU, block, parallel, Matrix.one_apply, after, before, ite_and, mul_ite]
  split_ifs <;> rfl

omit [Fintype ι] [Fintype β] [Fintype γ] [Fintype σ] [Fintype r]
    [DecidableEq β] in
theorem withPorts_single (v : Early n ι β → ℂ) :
    withPorts σ r (spectator ι (single γ v)) =
      (single (ι × Extra γ σ r) v).submatrix (beforeEarly n ι β γ σ r) (before ι γ σ r) := by
  ext ⟨⟨i,⟨a,b⟩,s⟩,x⟩ ⟨⟨j,c,t⟩,y⟩
  simp [withPorts, liftU, block, spectator, single, beforeEarly, before, Matrix.one_apply,
    ite_and, ite_mul, mul_ite]
  split_ifs <;> grind

omit [Fintype ι] [Fintype β] [Fintype γ] [Fintype σ] [Fintype r] [DecidableEq ι]
    [DecidableEq σ] in
theorem portAction_eq (H : Blocks ι σ) :
    correction (β × γ) r H =
      (portAction β γ r H).submatrix (after ι β γ σ r) (after ι β γ σ r) := rfl

omit [Fintype ι] [Fintype β] [Fintype γ] [Fintype σ] [Fintype r] [DecidableEq σ] in
theorem portAction_early (H : Blocks ι σ) :
    correction (β × γ × Remainder n ι β) r H =
      ((1 : Matrix (Remainder n ι β) (Remainder n ι β) ℂ) ⊗ₖ portAction β γ r H).submatrix
        (afterEarly n ι β γ σ r) (afterEarly n ι β γ σ r) := by
  ext ⟨⟨i,⟨b,a,u⟩,s⟩,x⟩ ⟨⟨j,⟨c,d,v⟩,t⟩,y⟩
  simp [correction, liftH, portAction, afterEarly, after, Matrix.one_apply,
    ite_and, ite_mul, mul_ite]

end

end QuantumSwitch.Accuracy.TwoSided.Program
