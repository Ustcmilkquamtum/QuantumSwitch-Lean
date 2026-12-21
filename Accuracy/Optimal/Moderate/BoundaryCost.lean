import Accuracy.Optimal.Moderate.Truncated

/-! # The two exterior wires have total squared norm k times the original mass -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {n k : ℕ} [NeZero k] {C : Protocol k n}
  {D : Fin n → Geometry k} {s t : Fin n} {c : Pattern n}

variable {G : Type}

def extendOuter (b : Bit) (u : Pair k × G → ℂ) (r j : Pair k) (g : G) :=
  if b = 0 then
    if r.2 = j.2 then u ((j.1,r.1),g) else 0
  else
    if r.1 = j.1 then u ((j.2,r.2),g) else 0

omit [NeZero k] in
theorem extendOuter_mass [Fintype G] (b : Bit) (u : Pair k × G → ℂ) :
    ∑ r, ∑ j, ∑ g, ‖extendOuter b u r j g‖^2 = k * weight u := by
  rw [weight,Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  by_cases h : b = 0
  · simp only [extendOuter,ite_true,h,Fintype.sum_prod_type,apply_ite (norm : ℂ → ℝ),
      norm_zero,ite_pow,zero_pow (by decide : 2 ≠ 0),Finset.sum_ite_irrel,Finset.sum_const_zero,
      Finset.sum_ite_eq,Finset.mem_univ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,← Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  · simp only [extendOuter,ite_eq_right h,Fintype.sum_prod_type,apply_ite (norm : ℂ → ℝ),
      norm_zero,ite_pow,zero_pow (by decide : 2 ≠ 0),Finset.sum_ite_irrel,Finset.sum_const_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    congr 1
    rw [Finset.sum_comm]

def pinsEquiv (C : Protocol k n) :
    (Pair k × Residue C) ≃ Space C (Private k) (Fin k) where
  toFun p :=
    let ((i,o),h,z,b,t,j) := p
    (i,h,z,b,t,j,o)
  invFun p :=
    let (i,h,z,b,t,j,o) := p
    ((i,o),h,z,b,t,j)
  left_inv _ := rfl
  right_inv _ := rfl

omit [NeZero k] in
theorem edge_mass (b : Bit) (v : State C) :
    ∑ r, weight (edge b v r) = k * weight v := by
  let w := v ∘ pinsEquiv C
  have he : weight w = weight v := (pinsEquiv C).sum_comp (fun z => ‖v z‖^2)
  rw [← he,← extendOuter_mass b]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [weight,Fintype.sum_prod_type]
  conv => lhs; arg 2; ext; rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv => rhs; rw [Fintype.sum_prod_type]
  rfl

omit [NeZero k] in
theorem encoded_mass (D : Fin n → Geometry k) (b : Bit) (v : State C) :
    weight (encoded D b v) = k * weight v := by
  rw [panel_weight,← edge_mass b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [panel_encoded,endpoint,fibres_iso (fun t => labelled_iso (D t))]


end QuantumSwitch.Accuracy.Optimal.Moderate
