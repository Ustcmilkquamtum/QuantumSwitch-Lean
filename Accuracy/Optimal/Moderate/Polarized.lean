import Accuracy.Optimal.Moderate.Rectangle

/-! # Polarization of the positive and centered array entries -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

variable {k n a b g h : ℕ} {G : Type} [Fintype G] {s t : Fin n}
  {I J X Y : Finset (Fin n)}

section Projectors

variable {U : Type} [Fintype U] {L N : Module.End ℂ (U → ℂ)}

theorem compose_proj (hL : Projector L) (hN : Projector N) (hc : ∀ x, N (L x) = L (N x)) :
    Projector (L * N) := by
  constructor
  · intro x y
    simp only [Module.End.mul_apply,hL.adjoint,hN.adjoint,hc]
  · intro x
    simp only [Module.End.mul_apply,hc,hL.square,hN.square]

theorem polar_proj (h : Projector L) (x y : U → ℂ) :
    2 * (overlap x (L y)).re = weight (L x) + weight (L y) - weight (L (x-y)) := by
  have hc : overlap y (L x) = conj (overlap x (L y)) := by
    rw [h.adjoint y]
    simp [overlap,mul_comm]
  have e := h.expectation (x-y)
  rw [overlap_sub_left,map_sub,overlap_sub_right,overlap_sub_right,h.expectation,h.expectation,hc] at e
  have e' := congrArg Complex.re e
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.conj_re] at e'
  rw [map_sub]
  linarith only [e']

end Projectors

def debit (k : ℕ) : ℝ := ((k : ℝ)⁻¹)^2

theorem debit_nonneg (k : ℕ) : 0 ≤ debit k := sq_nonneg _

def adjusted (i j : Site n) (v : Wave n (Fin k) G) :=
  link i j v - (debit k : ℂ) • v

def centeredTest (t s : Fin n) (v : Wave n (Fin k) G) :=
  top t (adjusted (half t) (stored s) (adjusted (half s) target v))

def correction (t s : Fin n) (v : Wave n (Fin k) G) :=
  weight (middle t s (top t v)) + weight (lastTest s (top t v))

theorem centered_pair (t s : Fin n) (u v : Wave n (Fin k) G) :
    (overlap u (centeredTest t s v)).re =
      (overlap u (triple t s v)).re -
      debit k * ((overlap u (top t (middle t s v))).re +
        (overlap u (top t (lastTest s v))).re) +
      (debit k)^2 * (overlap u (top t v)).re := by
  simp only [centeredTest,adjusted,triple,middle,lastTest,map_sub,map_smul,overlap_sub_right,
    overlap_smul_right,Complex.sub_re,Complex.re_ofReal_mul]
  ring

theorem centered_entry (hs : s ≠ t) (u v : Wave n (Fin k) G) :
    weight (triple t s u) ≤
      2 * (overlap u (centeredTest t s v)).re + weight (triple t s (u-v)) +
      debit k * (correction t s u + correction t s v) +
      (debit k)^2 * weight (top t (u-v)) := by
  have h₁ := compose_proj (P_proj (T:=Fin k) (G:=G) t) (Q_proj t s) (QP hs t)
  have h₂ := compose_proj (P_proj (T:=Fin k) (G:=G) t) (R_proj s) (RP t s)
  have h₃ := compose_proj h₁ (R_proj s) (fun x => by simp only [Module.End.mul_apply,
    RP,← QR hs.symm])
  have hp := polar_proj (P_proj (T:=Fin k) (G:=G) t) u v
  have hq := polar_proj h₁ u v
  have hr := polar_proj h₂ u v
  have hh := polar_proj h₃ u v
  simp only [Module.End.mul_apply] at hq hr hh
  have ha := debit_nonneg k
  have hx := mul_nonneg ha (weight_nonneg (P t (Paper.Lower.Reverse.Q t s (u-v))))
  have hy := mul_nonneg ha (weight_nonneg (P t (R s (u-v))))
  have hz := mul_nonneg (sq_nonneg (debit k))
    (add_nonneg (weight_nonneg (P t u)) (weight_nonneg (P t v)))
  have hw := weight_nonneg (P t (Paper.Lower.Reverse.Q t s (R s v)))
  rw [centered_pair]
  have hc (w : Wave n (Fin k) G) : correction t s w =
      weight (P t (Paper.Lower.Reverse.Q t s w)) + weight (P t (R s w)) := by
    change weight (Paper.Lower.Reverse.Q t s (P t w)) + weight (R s (P t w)) = _
    rw [QP hs, RP]
  rw [hc,hc]
  change weight (P t (Paper.Lower.Reverse.Q t s (R s u))) ≤
    2 * ((overlap u (P t (Paper.Lower.Reverse.Q t s (R s v)))).re -
      debit k * ((overlap u (P t (Paper.Lower.Reverse.Q t s v))).re + (overlap u (P t (R s v))).re) +
      debit k ^ 2 * (overlap u (P t v)).re) + weight (P t (Paper.Lower.Reverse.Q t s (R s (u-v)))) +
      _ + debit k ^ 2 * weight (P t (u-v))
  linarith only [hh,hw,hx,hy,hz,congrArg (debit k * ·) hq,congrArg (debit k * ·) hr,
    congrArg (debit k ^ 2 * ·) hp]


end QuantumSwitch.Accuracy.Optimal.Moderate
