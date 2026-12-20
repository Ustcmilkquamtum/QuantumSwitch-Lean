import Accuracy.Lower.Frame.PortBound

/-!
# The spectator estimate for arbitrary positive tests

Factor the positive test as a sum of squares, storing the row of
the square root in S. The partial trace bound says exactly that the
coefficient matrix B is bounded. The matrix C extracts a k-dimensional
leg from each private record, including any local inverse-metric filter.
No independence assumption on the tested state is needed.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT

variable {T X Y : Register} {n : ℕ} {E R K S : Type}
  [Fintype E] [Fintype R] [Fintype K] [Fintype S]
  {c : Comb T X Y n} {a b : ℝ}

/-- Act only on the external spectator. -/
def refMap (c : Comb T X Y n) (E : Type) (B : Matrix S R ℂ) :
    (Space c E R → ℂ) →ₗ[ℂ] (Space c E S → ℂ) where
  toFun v p := ∑ r, B p.1 r * v (r,p.2)
  map_add' v w := by funext z; simp [mul_add, Finset.sum_add_distrib]
  map_smul' t v := by funext z; simp [Finset.mul_sum, mul_left_comm]

theorem ref_bound {B : Matrix S R ℂ} (hb : Bound b B) (v : Space c E R → ℂ) :
    weight (refMap c E B v) ≤ b * weight v := by
  have he {A H : Type} [Fintype A] [Fintype H] (u : A × H → ℂ) :
      weight u = ∑ y, weight (fun x => u (x,y)) := by
    simp only [weight, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [he, he v, Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => hb (fun r => v (r,y))

def contract (B : Matrix (S × K) R ℂ) (C : Matrix (K × E) E ℂ) :
    Matrix (S × E) (R × E) ℂ :=
  Matrix.of fun p q => ∑ k, B (p.1,k) q.1 * C (k,p.2) q.2

def block (B : Matrix (S × K) R ℂ) (s : S) : Matrix K R ℂ :=
  Matrix.of fun k r => B (s,k) r

private theorem block_score (B : Matrix (S × K) R ℂ) (v : Space c E R → ℂ) :
    weight (refMap c E B v) = ∑ s, weight (refMap c E (block B s) v) := by
  simp only [weight, Fintype.sum_prod_type, refMap, block, Matrix.of_apply, LinearMap.coe_mk,
    AddHom.coe_mk]

private theorem triple_sum {D A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [AddCommMonoid D] (f : A → B → C → D) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ j, ∑ i, f i j k := by
  rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [Fintype S] in
theorem contract_point (B : Matrix (S × K) R ℂ) (C : Matrix (K × E) E ℂ)
    (v : Space c E R → ℂ) (s : Fin n) (y : S) (p : (Fin n → E) × c.env × Y) :
    touch c s (contract B C) v (y,p) =
      touch c s (port C) (refMap c E (block B y) v) ((),p) := by
  rcases p with ⟨h,q⟩
  simp only [touch_apply, contract, port, Matrix.of_apply, Fintype.sum_prod_type,
    block, refMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum]
  rw [triple_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem contract_score (B : Matrix (S × K) R ℂ) (C : Matrix (K × E) E ℂ)
    (v : Space c E R → ℂ) (s : Fin n) :
    weight (touch c s (contract B C) v) =
      ∑ y, weight (touch c s (port C) (refMap c E (block B y) v)) := by
  rw [weight_prod]
  apply Finset.sum_congr rfl
  intro y _
  rw [weight_prod (touch _ _ _ _), Fintype.sum_unique]
  simp only [contract_point]

/-- A.S5.2, spectator inequality, with a local extraction map at every
tested slot. The bound depends on the number of tested slots only. -/
theorem spectator {B : Matrix (S × K) R ℂ} {C : Matrix (K × E) E ℂ}
    (hb : Bound b B) (hc : Bound a C) (ha : 0 ≤ a)
    (I : Finset (Fin n)) (v : Space c E R → ℂ) :
    ∑ s ∈ I, weight (touch c s (contract B C) v) ≤
      a * ((Fintype.card K : ℝ) + I.card) * (b * weight v) := by
  simp_rw [contract_score]
  rw [Finset.sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (ref_bound hb v) (by positivity))
  rw [block_score, Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => port_bound_sum hc ha I (refMap c E (block B y) v)

end QuantumSwitch.Accuracy.Lower.Frame
