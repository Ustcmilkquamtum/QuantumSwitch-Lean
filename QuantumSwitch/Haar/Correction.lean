import QuantumSwitch.Haar.Adjoint

/-! # The content correction in the Haar multiplication rule -/

open Matrix MvPolynomial
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype K] [DecidableEq K]
  (ι : K ↪ E) {p q : Poly E K} {n : ℕ} {b c : ℤ}

omit [Nonempty E] in
theorem adjunction_formula (n : ℕ) (a : E) (i : K) (g : Poly E K) :
    adjunction a i g =
      (Fintype.card E : ℂ) • (X (a,i) * g) + casimir (n+1) (X (a,i) * g) -
        X (a,i) * casimir n g := by
  rw [adjunction, casimir_mul_X]
  abel

theorem adjoint_block (a : E) (i : K) (hp : casimir n p = (b : ℂ) • p)
    (hq : casimir (n+1) q = (c : ℂ) • q) :
    (full ι).ip p (pderiv (a,i) q) =
      ((Fintype.card E : ℂ) + c - b) * (full ι).ip (X (a,i) * p) q := by
  let M := full ι
  have he (f g : Poly E K) : M.ip (f - g) q = M.ip f q - M.ip g q := by
    rw [← M.ip_star q (f-g),M.ip_sub,map_sub,M.ip_star,M.ip_star]
  rw [coordinate_adjoint, adjunction_formula n,hp,mul_smul_comm]
  change M.ip _ _ = _ * M.ip _ _
  rw [he,M.ip_add_left,M.ip_smul_left,map_natCast,M.ip_smul_left,map_intCast,
    ← M.ip_casimir,hq,M.ip_smul]
  ring

theorem projected_block (a : E) (i : K) (hp : casimir n p = (b : ℂ) • p)
    (hq : casimir (n+1) q = (c : ℂ) • q)
    (h : (Fintype.card E : ℂ) + c - b ≠ 0) :
    pairing (evaluate ι p) (fun V => conj (V.val a (ι i)) * evaluate ι q V) =
      (full ι).ip p (pderiv (a,i) q) / ((Fintype.card E : ℂ) + c - b) := by
  rw [adjoint_block ι a i hp hq, mul_div_cancel_left₀ _ h,pairing_factor]
  change _ = pairing (evaluate ι (X (a,i) * p)) (evaluate ι q)
  unfold evaluate
  simp only [map_mul,value_X]
  rfl

end QuantumSwitch.Haar
