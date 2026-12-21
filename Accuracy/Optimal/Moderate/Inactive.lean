import Accuracy.Optimal.Moderate.Protocol

/-! # The inert branch keeps the same logical copy at both controls -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k n : ℕ} [NeZero k]

def inertChain (p : ℝ) (A : Geometry k) (i : Fin k) (e : Private k × Private k) : ℂ :=
  (coeff (1-p) * bell k ^ 2) * ∑ x,
    left (A.recVec 0 i x) e.1 * right (ket (0,1,x)) e.2

theorem inertChain_pair {p : ℝ} (hu : p ≤ 1) (A : Geometry k) (i : Fin k) :
    overlap (inertChain p A i) (inertChain p A i) =
      ((1-p : ℝ) : ℂ) * ((k : ℂ)⁻¹)^2 * k := by
  let U (x : Fin k) := right (A := Record k) (ket ((0,1,x) : Record k))
  let W (x : Fin k) := left (B := Record k) (A.recVec 0 i x)
  have he := tensor_pair (coeff (1-p) * bell k ^ 2) U U W W
  rw [overlap, Fintype.sum_prod_type]
  rw [map_mul, map_pow, conj_coeff, conj_bell, mul_mul_mul_comm, coeff_sq (sub_nonneg.mpr hu),
    ← mul_pow, bell_sq] at he
  have ht (e f : Private k) (x : Fin k) : U x f * W x e = W x e * U x f :=
    mul_comm _ _
  simp only [ht] at he
  refine he.trans ?_
  simp [U,W,Geometry.rec_same]

theorem inertChain_weight {p : ℝ} (hu : p ≤ 1) (A : Geometry k) :
    ∑ e, weight (fun i => inertChain p A i e) = 1-p := by
  apply Complex.ofReal_injective
  simp only [weight, Complex.ofReal_sum]
  rw [Finset.sum_comm]
  have h (i : Fin k) :
      (∑ e, ((‖inertChain p A i e‖^2 : ℝ) : ℂ)) = ((1-p : ℝ) : ℂ) * ((k : ℂ)⁻¹)^2 * k := by
    rw [← Complex.ofReal_sum]
    change (weight (inertChain p A i) : ℂ) = _
    rw [← overlap_self, inertChain_pair hu]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  field_simp

def inert (k : ℕ) [NeZero k] (b c : Bit) : Visible k := (b,0,c,0)

def pick (k : ℕ) [NeZero k] (b c : Bit) : Matrix (Fin k) (Branch k) ℂ :=
  Matrix.of fun i x => if x = (inert k b c,i) then 1 else 0

theorem pick_apply (b c : Bit) (u : Branch k → ℂ) (i : Fin k) :
    (pick k b c *ᵥ u) i = u (inert k b c,i) := by
  simp [pick,Matrix.mulVec,dotProduct,ite_mul]

theorem pick_bound (k : ℕ) [NeZero k] (b c : Bit) : Bound 1 (pick k b c) := by
  intro u
  rw [one_mul,weight_prod u]
  simp only [weight,pick_apply]
  exact Finset.single_le_sum (f := fun y => ∑ i, ‖u (y,i)‖^2)
    (fun _ _ => by positivity) (Finset.mem_univ (inert k b c))

theorem inert_column (G : Geometry k) (p : ℝ) (V : Basis k) (e : Private k) (c : Bit)
    (x : Fin k) :
    query G.L p V e (0,c,0) (1,c,x) =
      coeff (1-p) * right (ket (0,1,x)) e := by
  cases e <;> simp [display,out,extra,ket,right]

theorem inert_compose (A B : Geometry k) (p : ℝ) (U V : Basis k)
    (e : Private k × Private k) (c : Bit) (i : Fin k) :
    bell k * (query B.L p V e.2 * query A.L p U e.1) (0,c,0) (0,c,i) =
      inertChain p A i e := by
  rw [Matrix.mul_apply, first_column, inertChain, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [inert_column]
  ring

theorem pick_ideal_zero (p : ℝ) (A B : Location k n) (c : Bit) (e : Private k × Private k) :
    pick k 0 c *ᵥ runVec (ideal p A B) (probe k 0 c) e = fun i => inertChain p A.G i e := by
  funext i
  rw [pick_apply,run_probe]
  simpa [inert,ideal] using inert_compose A.G B.G p A.V B.V e c i

theorem pick_ideal_one (p : ℝ) (A B : Location k n) (c : Bit) (e : Private k × Private k) :
    pick k 1 c *ᵥ runVec (ideal p A B) (probe k 1 c) e = fun i => inertChain p B.G i e.swap := by
  funext i
  rw [pick_apply,run_probe]
  simpa [inert,ideal] using inert_compose B.G A.G p B.V A.V e.swap c i

theorem pick_ideal {p : ℝ} (hu : p ≤ 1) (A B : Location k n) (b c : Bit) :
    (test (ideal p A B) (probe k b c) (probe k b c) ((pick k b c)ᴴ * pick k b c)).re =
      1-p := by
  rw [test_weight, Complex.ofReal_re]
  fin_cases b
  · simp only [Fin.zero_eta,pick_ideal_zero,inertChain_weight hu]
  · change (∑ e, weight (pick k 1 c *ᵥ runVec (ideal p A B) (probe k 1 c) e)) = 1-p
    simp only [pick_ideal_one]
    exact ((Equiv.prodComm _ _).sum_comp (fun e => weight (fun i => inertChain p B.G i e))).trans
      (inertChain_weight hu B.G)

end QuantumSwitch.Accuracy.Optimal.Moderate
