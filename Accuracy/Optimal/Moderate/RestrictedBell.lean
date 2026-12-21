import Accuracy.Optimal.Moderate.BellBlocks

/-!
# Bell sums after compression to a subspace of the spectator

The rank in the numerator is the dimension of the domain of the embedding.
Only the selected list has to obey the row cutoff.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Young Shared Equiv Lower Lower.Frame
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

variable {n : ℕ} {T D : Type}
    [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D]

open Young.Bell

omit [DecidableEq T] [Fintype D] [DecidableEq D] in
theorem amp_identity {E : Type} [Fintype E] (M : Matrix D T ℂ)
    (v : E × T → ℂ) [DecidableEq E] (a : E) (x : D) :
    (((1 : CMatrix E) ⊗ₖ M) *ᵥ v) (a,x) = (M *ᵥ fun y => v (a,y)) x := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type, Matrix.one_apply,ite_mul]

theorem cap_slices {E : Type} [Fintype E] [DecidableEq E] {h : ℕ}
    (v : E × Words n T → ℂ) :
    (((1 : CMatrix E) ⊗ₖ rowCut T n h) *ᵥ v = v) ↔
      ∀ a : E, rowCut T n h *ᵥ (fun x => v (a,x)) = (fun x => v (a,x)) := by
  constructor
  · intro hv a
    funext x
    rw [← amp_identity, hv]
  · intro hv
    funext ⟨a,x⟩
    rw [amp_identity,hv a]

theorem piece_caps {h : ℕ} (A : Matrix D T ℂ) (B : CMatrix T) (w : Words n (Option T))
    {v : D × Words n T → ℂ}
    (hv : ((1 : CMatrix D) ⊗ₖ rowCut T n h) *ᵥ v = v) :
    let u := ((1 : CMatrix D) ⊗ₖ piece A B w) *ᵥ v
    ((1 : CMatrix D) ⊗ₖ rowCut D (chosen w).card h) *ᵥ u = u := by
  intro u
  apply (cap_slices u).mpr
  intro a
  simp only [u,amp_identity]
  exact piece_rows A B w ((cap_slices v).mp hv a)

theorem piece_mass {A : Matrix D T ℂ} {B : CMatrix T} (ha : Aᴴ * A + Bᴴ * B = 1)
    (v : D × Words n T → ℂ) :
    ∑ w : Words n (Option T), weight (((1 : CMatrix D) ⊗ₖ piece A B w) *ᵥ v) = weight v := by
  have he : (∑ w : Words n (Option T), ((1 : CMatrix D) ⊗ₖ piece A B w)ᴴ *
      ((1 : CMatrix D) ⊗ₖ piece A B w)) = 1 := by
    simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul]
    have hit : (∑ w : Words n (Option T), (1 : CMatrix D) ⊗ₖ
        ((piece A B w)ᴴ * piece A B w)) =
        (1 : CMatrix D) ⊗ₖ (∑ w : Words n (Option T), (piece A B w)ᴴ * piece A B w) := by
      ext x y
      simp [Matrix.sum_apply, Finset.mul_sum]
    rw [hit,piece_sum ha,Matrix.one_kronecker_one]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,← overlap_self v]
  conv => rhs; rhs; rw [← one_mulVec v,← he,sum_mulVec]
  rw [overlap_sum_right]
  apply Finset.sum_congr rfl
  intro w _
  rw [← overlap_self,← mulVec_mulVec,adjoint_pair (((1 : CMatrix D) ⊗ₖ piece A B w)ᴴ),
    Matrix.conjTranspose_conjTranspose]

theorem cap_norm_bound [Nonempty T] {h : ℕ} (hh : 0 < h) (v : T × Words n T → ℂ)
    (hv : ((1 : CMatrix T) ⊗ₖ rowCut T n h) *ᵥ v = v) :
    (overlap v (collective T n *ᵥ v)).re ≤ ((Fintype.card T : ℝ) + h) * weight v := by
  let P := (1 : CMatrix T) ⊗ₖ rowCut T n h
  let M := P * Γ T n * P
  have he : overlap v (Γ T n *ᵥ v) = overlap v (M *ᵥ v) := by
    have hp : Pᴴ = P := by simp [P, Matrix.conjTranspose_kronecker, rowCut_adjoint]
    unfold M
    rw [Matrix.mul_assoc,← Matrix.mulVec_mulVec,adjoint_pair P,hp,← Matrix.mulVec_mulVec]
    exact congrArg₂ overlap hv.symm (congrArg (Γ T n *ᵥ ·) hv.symm)
  have hb : (overlap v (M *ᵥ v)).re ≤ ‖M‖ * weight v := by
    apply le_trans (Complex.re_le_norm _)
    have hsq := (overlap_sq v (M *ᵥ v)).trans
      (mul_le_mul_of_nonneg_left (Bound.of_norm M v) (weight_nonneg v))
    rw [show weight v * (‖M‖ ^ 2 * weight v) = (‖M‖ * weight v) ^ 2 by ring] at hsq
    exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (weight_nonneg _))
  rw [collective,smul_mulVec,overlap_smul_right,he]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  let d : ℝ := Fintype.card T
  have hd : 0 < d := by unfold d; positivity
  have hn : ‖M‖ ≤ 1 + ((h : ℝ) - 1)/d := row_bound T n h hh
  have hle : d * ‖M‖ ≤ d + h := by
    apply (mul_le_mul_of_nonneg_left hn hd.le).trans
    field_simp
    linarith
  refine (mul_le_mul_of_nonneg_left hb hd.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hle (weight_nonneg v)

theorem restricted_raw [Nonempty T] [Nonempty D] {A : Matrix D T ℂ} {B : CMatrix T}
    (ha : Aᴴ * A + Bᴴ * B = 1) {h : ℕ} (hh : 0 < h) (v : D × Words n T → ℂ)
    (hv : ((1 : CMatrix D) ⊗ₖ rowCut T n h) *ᵥ v = v) :
    let L := Aᵀ ⊗ₖ (1 : CMatrix (Words n T))
    (overlap v ((Lᴴ * collective T n * L) *ᵥ v)).re ≤
      ((Fintype.card D : ℝ) + h) * weight v := by
  intro L
  unfold L
  rw [collective_pullback ha, sum_mulVec,overlap_sum_right,Complex.re_sum]
  conv => rhs; rhs; rw [← piece_mass ha v]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [Matrix.mul_assoc,← mulVec_mulVec,adjoint_pair,Matrix.conjTranspose_conjTranspose,
      ← mulVec_mulVec]
  exact cap_norm_bound hh _ (piece_caps A B w hv)

theorem restricted_bell [Nonempty T] [Nonempty D] {K : Matrix T D ℂ}
    (hk : Kᴴ * K = 1) {h : ℕ} (hh : 0 < h) (v : T × Words n T → ℂ)
    (hv : ((1 : CMatrix T) ⊗ₖ rowCut T n h) *ᵥ v = v)
    (he : ((K * Kᴴ) ⊗ₖ (1 : CMatrix (Words n T))) *ᵥ v = v) :
    (overlap v (Γ T n *ᵥ v)).re ≤
      (((Fintype.card D : ℝ) + h) / Fintype.card T) * weight v := by
  let A := Kᵀ
  let B := 1 - Aᴴ * A
  let L := K ⊗ₖ (1 : CMatrix (Words n T))
  let u := Lᴴ *ᵥ v
  have had : A * Aᴴ = 1 := by
    unfold A
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
      ← Matrix.transpose_mul,hk,Matrix.transpose_one]
  have ha : Aᴴ * A + Bᴴ * B = 1 := by
    have hb : Bᴴ = B := by simp [B]
    have hs : B * B = B := by
      unfold B
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.mul_assoc Aᴴ A (Aᴴ * A), ← Matrix.mul_assoc A,had,Matrix.one_mul,
        sub_self,sub_zero]
    rw [hb,hs]
    unfold B
    abel
  have hlu : L *ᵥ u = v := by
    unfold u L
    rw [Matrix.mulVec_mulVec,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.one_mul,he]
  have hw : weight u = weight v := by
    apply Complex.ofReal_injective
    rw [← overlap_self,← overlap_self v]
    change overlap (Lᴴ *ᵥ v) u = overlap v v
    rw [← adjoint_pair,hlu]
  have hr : ((1 : CMatrix D) ⊗ₖ rowCut T n h) *ᵥ u = u := by
    have hco : ((1 : CMatrix D) ⊗ₖ rowCut T n h) * Lᴴ =
        Lᴴ * ((1 : CMatrix T) ⊗ₖ rowCut T n h) := by
      unfold L
      simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
    unfold u
    rw [Matrix.mulVec_mulVec,hco,← Matrix.mulVec_mulVec,hv]
  have ht := restricted_raw ha hh u hr
  dsimp only [A,Matrix.transpose_transpose] at ht
  change (overlap u ((Lᴴ * collective T n * L) *ᵥ u)).re ≤ _ at ht
  rw [Matrix.mul_assoc,← Matrix.mulVec_mulVec,adjoint_pair,Matrix.conjTranspose_conjTranspose,
    ← Matrix.mulVec_mulVec,hlu,hw,collective,smul_mulVec,overlap_smul_right] at ht
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at ht
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : (0:ℝ) < Fintype.card T),mul_comm]
  exact ht

end QuantumSwitch.Accuracy.Optimal.Moderate
