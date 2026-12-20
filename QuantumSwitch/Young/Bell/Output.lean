import QuantumSwitch.Young.Bell.Action
import QuantumSwitch.Young.Bounds
import QuantumSwitch.Young.Resolvent

/-!
# Upper bound on the sum of Bell projections

A shift above the largest permitted content is invisible at the last
port. Permutation covariance makes it invisible at every port. This
argument includes all zero eigenvalues and does not cancel the insertion.
-/

open QIT Matrix Equiv
open scoped Classical Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace QuantumSwitch.Young.Bell

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

theorem unseen {A : CMatrix (T × Words n T)}
    (ha : ∀ g, Commute A (onPorts T n g)) (s : Fin n) (t : ℝ)
    (h : ∀ w, A *ᵥ w = t • w → (J T s)ᴴ *ᵥ w = 0)
    (v : T × Words n T → ℂ) (hv : A *ᵥ v = t • v) : Γ T n *ᵥ v = 0 := by
  rw [Γ, sum_mulVec]
  apply Finset.sum_eq_zero
  intro r _
  let g := swap s r
  have he : A *ᵥ ((onPorts T n g)ᴴ *ᵥ v) = t • ((onPorts T n g)ᴴ *ᵥ v) := by
    rw [onPorts_unitary T n g, mulVec_mulVec, (ha _).eq, ← mulVec_mulVec, hv, mulVec_smul]
  have hg := onPorts_projector (T := T) g s
  rw [show g s = r from swap_apply_left s r] at hg
  rw [← hg, conjTranspose_mul, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    h _ he, mulVec_zero, mulVec_zero]

def selection (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) (p : YoungDiagram → Prop) :=
  cut (onPorts_unitary T n) (p ∘ shapeOf)

theorem selection_commutes (p : YoungDiagram → Prop) :
    Commute (selection T n p) (Γ T n) := cut_commutes _ _ _ Γ_perm

theorem selection_pos (p : YoungDiagram → Prop) :
    (Γ T n * selection T n p).PosSemidef := by
  have he := (Γ_nonneg (T := T) n).conjTranspose_mul_mul_same (selection T n p)
  have ha : (selection T n p)ᴴ = selection T n p := cut_adjoint _ _
  have hs : selection T n p * selection T n p = selection T n p := cut_square _ _
  rw [ha, (selection_commutes p).eq, Matrix.mul_assoc, hs] at he
  exact he

variable [Nonempty T]

theorem last_readout :
    (J T (Fin.last n))ᴴ * Γ T (n+1) =
      (J T (Fin.last n))ᴴ * (1 + (((Fintype.card T : ℝ)⁻¹ : ℝ) : ℂ) •
        X (onPorts T (n+1)) (Fin.last n)) := by
  have h := congrArg Matrix.conjTranspose (Γ_last (T := T) (n := n))
  rw [conjTranspose_mul, (Γ_nonneg _).isHermitian.eq, conjTranspose_mul,
    conjTranspose_add, conjTranspose_one, conjTranspose_smul,
    ((onPorts_unitary T (n+1)).x _).eq] at h
  simpa using h

theorem Γ_selection_le (p : YoungDiagram → Prop) (b : ℝ) (hb : 0 ≤ b)
    (hp : ∀ μ, μ.card = n+1 → p μ →
      1 + ((μ.rowLen 0 : ℝ) - 1) / (Fintype.card T : ℝ) ≤ b) :
    Γ T (n+1) * selection T (n+1) p ≤ b • (1 : CMatrix (T × Words (n+1) T)) := by
  let h := onPorts_unitary T (n+1)
  let A := Γ T (n+1) * selection T (n+1) p
  have ha : ∀ g, Commute A (onPorts T (n+1) g) :=
    fun g => (Γ_perm g).mul_left (cut_shape_perm h p g)
  apply le_of_eigen (selection_pos p).isHermitian
  intro t v hv he
  by_contra! ht
  have ht' : t ≠ 0 := (hb.trans_lt ht).ne'
  have hx (x) (hw : Weight (onPorts T (n+1)) x) (hh : (p ∘ shapeOf) (word x)) :
      t ≠ 1 + (Fintype.card T : ℝ)⁻¹ * x (Fin.last n) := by
    have hu := (hw.admissible h).weight_bounds (Fin.last n)
    have hr : x (Fin.last n) ≤ ((diagram x).rowLen 0 : ℝ) - 1 := by
      rw [← hw.cast_word h, hw.diagram_eq h]
      exact_mod_cast hu.2
    apply ne_of_gt
    rw [mul_comm, ← div_eq_mul_inv]
    refine lt_of_le_of_lt ?_ ht
    exact (add_le_add_right (div_le_div_of_nonneg_right hr (by positivity)) _).trans
      (hp _ (hw.size h) hh)
  obtain ⟨R,hR,hc⟩ := resolvent h (p ∘ shapeOf) (Fin.last n)
    (Fintype.card T : ℝ)⁻¹ t ht' hx
  have hz : ∀ w, A *ᵥ w = t • w → (J T (Fin.last n))ᴴ *ᵥ w = 0 := by
    intro w hw
    refine invisible ?_ (hc A ha) hR hw
    unfold A selection
    rw [← Matrix.mul_assoc, last_readout, Matrix.mul_assoc]
  have hu := unseen ha (Fin.last n) t hz v he
  rw [← (selection_commutes p).eq, ← mulVec_mulVec, hu, mulVec_zero] at he
  exact (smul_ne_zero ht' hv) he.symm

theorem compressed_bound (p : YoungDiagram → Prop) (b : ℝ) (hb : 0 ≤ b)
    (hp : ∀ μ, μ.card = n → p μ →
      1 + ((μ.rowLen 0 : ℝ) - 1) / (Fintype.card T : ℝ) ≤ b) :
    let P := (1 : CMatrix T) ⊗ₖ cut (wires_unitary T n) (p ∘ shapeOf)
    ‖P * Γ T n * P‖ ≤ b := by
  intro P
  have hs : P = selection T n p :=
    (amplify_cut (wires_unitary T n) (onPorts_unitary T n) (fun _ => rfl) _).symm
  have hq : selection T n p * selection T n p = selection T n p := cut_square _ _
  rw [hs, (selection_commutes p).eq, Matrix.mul_assoc, hq]
  cases n with
  | zero => simpa [Γ] using hb
  | succ n =>
    exact norm_of_pos_le (selection_pos p) hb (Γ_selection_le p b hb hp)

/-- The output estimate of S3.7, simultaneously for all shapes of width ≤ k. -/
theorem row_bound (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (n k : ℕ) (hk : 0 < k) :
    let P := (1 : CMatrix T) ⊗ₖ rowCut T n k
    ‖P * Γ T n * P‖ ≤ 1 + ((k : ℝ) - 1) / (Fintype.card T : ℝ) := by
  have h₁ : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  refine compressed_bound (T := T) (n := n) (fun μ => μ.rowLen 0 ≤ k) _
    (add_nonneg zero_le_one (div_nonneg (by linarith) (by positivity))) ?_
  intro μ _ hm
  exact add_le_add_right (div_le_div_of_nonneg_right
    (sub_le_sub (by exact_mod_cast hm) le_rfl) (by positivity)) _

theorem sector_bound (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (n : ℕ) (μ : YoungDiagram) (hμ : 0 < μ.rowLen 0) :
    let P := (1 : CMatrix T) ⊗ₖ schur T n μ
    ‖P * Γ T n * P‖ ≤ 1 + ((μ.rowLen 0 : ℝ) - 1) / (Fintype.card T : ℝ) := by
  have h₁ : 1 ≤ (μ.rowLen 0 : ℝ) := by exact_mod_cast hμ
  refine compressed_bound (T := T) (n := n) (fun ν => ν = μ) _
    (add_nonneg zero_le_one (div_nonneg (by linarith) (by positivity))) ?_
  rintro ν _ rfl
  exact le_rfl

end QuantumSwitch.Young.Bell
