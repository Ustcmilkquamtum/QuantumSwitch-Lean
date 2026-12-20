import QuantumSwitch.Haar.Dual.Frobenius

/-!
# The weighted Frobenius calculation

For simultaneous symmetry the ordinary Gram operator is scalar on the
Schur sector. Applying this once to each degree converts the unweighted
selection identity into the Haar adjoint of a coordinate multiplier.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

variable {T K : Type} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype K] [DecidableEq K] {n : ℕ} (ι : K ↪ T) {μ ν : YoungDiagram}

theorem inner_left {M : CMatrix (Words n T)} (hc : Symmetric M) (hs : schur T n μ * M = M)
    (hμ : μ.card = n) (N : CMatrix (Words n T)) :
    pairing (coeff (rep n) M) (coeff (rep n) N) = (weight T μ : ℂ) * (Nᴴ * M).trace := by
  have he : M * schur T n μ = M := (mean_commute hc (schur_algebra _ _ _)).eq.trans hs
  rw [ordinary_pair, ordinary _ hμ hc he, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem inner_right {M : CMatrix (Words n T)} (hc : Symmetric M) (hs : schur T n μ * M = M)
    (hμ : μ.card = n) (N : CMatrix (Words n T)) :
    pairing (coeff (rep n) N) (coeff (rep n) M) = (weight T μ : ℂ) * (Mᴴ * N).trace := by
  rw [← pairing_swap, inner_left hc hs hμ, map_mul, Complex.conj_ofReal, ← Complex.star_def,
    ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

omit [DecidableEq T] [Nonempty T] in
theorem weight_ratio (hn : n < Fintype.card T) (hμ : μ.card = n) (hν : ν.card = n+1)
    (hb : Branch μ ν) :
    (weight T ν : ℂ) * ((n : ℂ) + 1)⁻¹ =
      ((Fintype.card T : ℂ) + total ν - total μ)⁻¹ * (weight T μ : ℂ) := by
  have hd : μ.colLen 0 ≤ Fintype.card T := (colLen_le μ 0).trans (by omega)
  have hd' : ν.colLen 0 ≤ Fintype.card T := (colLen_le ν 0).trans (by omega)
  obtain ⟨⟨i,j⟩,hb⟩ := hb
  rw [weight, weight, ← gram_factor hν hd', ← gram_factor hμ hd, hb.product,
    Nat.factorial_succ]
  push_cast
  have hz : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_pos n).ne'
  rw [← add_sub_assoc, div_eq_mul_inv, div_eq_mul_inv, _root_.mul_inv_rev]
  calc
    _ = ((n : ℂ) + 1)⁻¹ * ((n : ℂ) + 1) *
        (((Fintype.card T : ℂ) + total ν - total μ)⁻¹ *
        ((n.factorial : ℂ) * (contentProduct (Fintype.card T) μ : ℂ)⁻¹)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hz, one_mul]

theorem mul_inner {M : CMatrix (Words (n+1) T)}
    (hM : Columns ι M) (hc : Symmetric M) (hs : schur T (n+1) ν * M = M)
    (hν : ν.card = n+1) {N : CMatrix (Words n T)} (hN : Columns ι N)
    (a : T) (u : K) :
    (Haar.full ι).ip (MvPolynomial.X (a,u) * form ι N) (form ι M) =
      (weight T ν : ℂ) * ((n : ℂ) + 1)⁻¹ *
        (((((n : ℂ) + 1) • pick M a (ι u))ᴴ) * N).trace := by
  change pairing (evaluate ι (MvPolynomial.X (a,u) * form ι N)) (evaluate ι (form ι M)) = _
  rw [← adjoin_form, form_eval ι (adjoin_columns ι hN a u), form_eval ι hM,
    inner_right hc hs hν, ← average_frob hc (adjoin N a (ι u)), frobenius_adjoint hc,
    mul_assoc]

theorem diff_inner {M : CMatrix (Words (n+1) T)} (hM : Columns ι M) (hc : Symmetric M)
    {N : CMatrix (Words n T)} (hN : Columns ι N) (hc' : Symmetric N)
    (hs' : schur T n μ * N = N) (hμ : μ.card = n) (a : T) (u : K) :
    (Haar.full ι).ip (form ι N) (MvPolynomial.pderiv (a,u) (form ι M)) =
      (weight T μ : ℂ) * (((((n : ℂ) + 1) • pick M a (ι u))ᴴ) * N).trace := by
  let C := ((n : ℂ) + 1) • pick M a (ι u)
  have hC : Columns ι C := fun x y hy => by
    unfold C
    rw [Matrix.smul_apply, pick_columns ι hM a (ι u) x y hy, smul_zero]
  have he : MvPolynomial.pderiv (a,u) (form ι M) = form ι C := by
    unfold C
    rw [derivative_form ι hc, form_smul, map_add, map_natCast, map_one]
  change pairing (evaluate ι (form ι N)) (evaluate ι (MvPolynomial.pderiv (a,u) (form ι M))) = _
  rw [he, form_eval ι hN, form_eval ι hC, inner_left hc' hs' hμ]

/-- The qh-adjoint identity obtained by the ratio of successive Haar weights. -/
theorem weighted_adjoint (hn : n < Fintype.card T) (hμ : μ ∈ shapes n)
    (hν : ν ∈ shapes (n+1)) {p q : Poly T K} (hp : p ∈ shape T K n μ)
    (hq : q ∈ shape T K (n+1) ν) (hb : Branch μ ν) (a : T) (u : K) :
    (Haar.full ι).ip (MvPolynomial.X (a,u) * p) q =
      (Haar.full ι).ip p (MvPolynomial.pderiv (a,u) q) /
        ((Fintype.card T : ℂ) + total ν - total μ) := by
  obtain ⟨M,hM,hc,hs,rfl⟩ := shape_tensor ι hn (mem_shapes.mp hν) hq
  obtain ⟨N,hN,hc',hs',rfl⟩ := shape_tensor ι hn.le (mem_shapes.mp hμ) hp
  rw [mul_inner ι hM hc hs (mem_shapes.mp hν) hN, diff_inner ι hM hc hN hc' hs' (mem_shapes.mp hμ),
    weight_ratio hn (mem_shapes.mp hμ) (mem_shapes.mp hν) hb, div_eq_mul_inv]
  ring

end QuantumSwitch.Haar.Dual
