import Accuracy.Allocation.Test.Agreement

/-! # Resolving the residual into disjoint output sectors -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {p : ℝ} {Z : CMatrix (Pair I)}

def scale (p : ℝ) (b : Fin 2) : ℂ := if b = 0 then 1 else decay p

def deltaD (C : Layout I T) (Q : SlotsMap I T H) (p : ℝ) (b : Fin 2) (d : Color)
    (i : I) (j : H.J) (w : H.P I j) :=
  amp C Q b d i j w (b,C.D d i) - scale p b * a C Q d j w ()

def deltaS (C : Layout I T) (Q : SlotsMap I T H) (b : Fin 2) (d : Color)
    (i : I) (j : H.J) (w : H.P I j) :=
  amp C Q b d i j w (b,C.s) - amp C Q 0 d i j w (0,C.s)

omit [DecidableEq I] in
theorem re_flag (C : Layout I T) (Q : SlotsMap I T H) (d : Color)
    (i : I) (j : H.J) (w : H.P I j) (y : Fin 2 × T) :
    flagTerm C d (g C Q d j) (i,w) y =
    if ∃ u, y = (1,C.E d u) then bellScale I * amp C Q 1 d i j w y else 0 := by
  classical
  by_cases h : ∃ u, y = (1,C.E d u)
  · simp only [h,ite_true]
    obtain ⟨u,rfl⟩ := h
    simp [flagTerm,g,flag,inserted,raw,flag_inj,amp,put]
  · push Not at h
    simp [flagTerm,h]

omit [DecidableEq I] in
theorem residual_entry (C : Layout I T) (Q : SlotsMap I T H) (p : ℝ) (b₀ : Fin 2)
    (d : Color) (i : I) (j : H.J) (w : H.P I j) (y : Fin 2 × T) :
    ‖(inserted C Q b₀ d j - predicted C p b₀ d (a C Q d j) (b C Q d j)
      (g C Q d j)) (i,w) y‖^2 =
      ‖bellScale I‖^2 * (‖lost C Q b₀ d i j w y‖^2 +
        (if y = (b₀,C.D d i) then ‖deltaD C Q p b₀ d i j w‖^2 else 0) +
        (if y = (b₀,C.s) then ‖deltaS C Q b₀ d i j w‖^2 else 0)) := by
  have nd : C.D d i ≠ C.s := by simp [Layout.D,Layout.s]
  have ne (u : I) : C.D d i ≠ C.E d u := by simp [Layout.D,Layout.E]
  have ns (u : I) : C.s ≠ C.E d u := by simp [Layout.s,Layout.E]
  have ins (x : Fin 2) (z : Fin 2 × T) :
      inserted C Q x d j (i,w) z = bellScale I * amp C Q x d i j w z := rfl
  have rt : b C Q d j (i,w) () = bellScale I * amp C Q 0 d i j w (0,C.s) := rfl
  have gg : goodRay C b₀ d i y ↔
      y = (b₀,C.D d i) ∨ y = (b₀,C.s) ∨ b₀ = 1 ∧ ∃ u, y = (1,C.E d u) := by
    obtain ⟨b,x⟩ := y
    simp only [goodRay,Prod.mk.injEq]
    grind
  have pred : predicted C p b₀ d (a C Q d j) (b C Q d j) (g C Q d j) (i,w) y =
      (if y = (b₀,C.D d i) then bellScale I * (scale p b₀ * a C Q d j w ()) else 0) +
      (if y = (b₀,C.s) then bellScale I * amp C Q 0 d i j w (0,C.s) else 0) +
      (if b₀ = 1 ∧ ∃ u, y = (1,C.E d u) then bellScale I * amp C Q 1 d i j w y else 0) := by
    fin_cases b₀ <;> simp [predicted,dataTerm,restTerm,rt,re_flag,scale,decay,mul_left_comm]
  rw [Matrix.sub_apply,ins,pred,lost]
  simp only [gg,deltaD,deltaS]
  by_cases hd : y = (b₀,C.D d i)
  · subst y
    simp [nd,ne,← mul_sub,mul_pow]
  by_cases hs : y = (b₀,C.s)
  · subst y
    simp [Ne.symm nd,ns,← mul_sub,mul_pow]
  by_cases hf : b₀ = 1 ∧ ∃ u, y = (1,C.E d u)
  · obtain ⟨rfl,hf⟩ := hf
    simp [hd,hs,hf]
  · simp [hd,hs,hf,mul_pow]

end QuantumSwitch.Accuracy.Allocation.Test
