import QuantumSwitch.Young.Multiplicity

/-! # Dimensions of the tensor sectors and the normalized Bell compression -/

open QIT Matrix Finset
open scoped ComplexOrder Kronecker
noncomputable section
namespace QuantumSwitch.Young

open Bell

variable {n d i j : ℕ} {μ ν : YoungDiagram} {T : Type} [Fintype T] [DecidableEq T]

theorem weyl_zero (hd : d < μ.colLen 0) : weyl d μ = 0 := by
  simp [weyl,weylR,hd.not_ge]

theorem weyl_complex (d : ℕ) (μ : YoungDiagram) :
    (weyl d μ : ℂ) = (weylR d μ : ℂ) := by
  rw [← weyl_cast,Complex.ofReal_natCast]

theorem zero_schur (h : (schur T n μ).trace = 0) : schur T n μ = 0 := by
  rw [← trace_conjTranspose_mul_self_eq_zero_iff, schur_adjoint,schur_square,h]

variable [Nonempty T]

theorem step_trace (hn : μ.card = n) (h : Adds μ ν (i,j))
    (ht : (schur T n μ).trace = (weyl (Fintype.card T) μ : ℂ) * specht μ) :
    ((contraction T n).block ν * schur T n μ).trace =
      (weyl (Fintype.card T) ν : ℂ) * specht μ := by
  by_cases hd : μ.colLen 0 ≤ Fintype.card T
  · rw [compressed_step hn hd h (schur_square T n μ),trace_smul,smul_eq_mul,ht,
      weyl_complex,weyl_complex,h.weylR_up hd,Complex.ofReal_mul]
    ring
  have hd' : Fintype.card T < ν.colLen 0 := by rw [h.height]; omega
  rw [weyl_zero (lt_of_not_ge hd),Nat.cast_zero,zero_mul] at ht
  rw [zero_schur ht,Matrix.mul_zero,trace_zero,weyl_zero hd',Nat.cast_zero,zero_mul]

theorem schur_trace (hμ : μ.card = n) :
    (schur T n μ).trace = (weyl (Fintype.card T) μ : ℂ) * specht μ := by
  induction n generalizing μ with
  | zero =>
    rw [bot_of_zero hμ,schur_bot,trace_one,weyl_complex,weylR_bot,specht_zero (by rfl)]
    simp [Words]
  | succ n ih =>
    let C := contraction T n
    have hs : (C.block μ).trace = (schur T (n+1) μ).trace := by
      rw [show C = contraction T n from rfl,contraction_eq,trace_smul,smul_eq_mul,lastPort_trace]
    have he : ∑ i ∈ lower μ μ.card, C.block μ * schur T n (shrink μ i) = C.block μ := by
      rw [sum_lower hμ (colLen_le μ 0) (fun ν => C.block μ * schur T n ν)
        (fun _ hb => C.vanishes hb), ← Matrix.mul_sum,schur_sum,Matrix.mul_one]
    rw [← hs,← he,trace_sum,specht_sum hμ (colLen_le μ 0),Nat.cast_sum, Finset.mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have ha := add_shrink ((mem_lower (colLen_le μ 0)).mp hi)
    have hn := Nat.succ.inj (ha.size.symm.trans hμ)
    exact step_trace hn ha (ih hn)

theorem height_zero (hn : μ.card = n) (hd : Fintype.card T < μ.colLen 0) :
    schur T n μ = 0 := by
  apply zero_schur
  rw [schur_trace hn,weyl_zero hd,Nat.cast_zero,zero_mul]

theorem Bell.lastPort_ratio (hμ : μ.card = n) (h : Branch μ ν) :
    (lastPort T n)ᴴ * ((1 : CMatrix T) ⊗ₖ schur T (n+1) ν) *
      lastPort T n * schur T n μ =
      ((weyl (Fintype.card T) ν : ℂ) /
        ((Fintype.card T : ℂ) * weyl (Fintype.card T) μ)) • schur T n μ := by
  by_cases hd : μ.colLen 0 ≤ Fintype.card T
  · obtain ⟨⟨i,j⟩,ha⟩ := h
    have he := lastPort_partial hμ hd ha
    have hn : (Fintype.card T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hu : (weylR (Fintype.card T) μ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (weylR_pos hd).ne'
    rw [← inv_smul_smul₀ hn ((lastPort T n)ᴴ * _ * _ * _),he, smul_smul,
      weyl_complex,weyl_complex,ha.weylR_up hd,Complex.ofReal_mul]
    congr 1
    field_simp
  rw [height_zero hμ (lt_of_not_ge hd), Matrix.mul_zero,smul_zero]

end QuantumSwitch.Young
