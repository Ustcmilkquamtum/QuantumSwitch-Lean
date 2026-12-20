import QuantumSwitch.Circuits.Kraus

/-!
# Terminal normalization in each order (Supplement S2.D)

The last operator may be non-unitary. Its effect on the trace depends
only on its Gram matrix. The induction retains all intermediate classical
outcomes and all quantum memories. In particular it makes no assumption on
the probability of the first query.
-/

noncomputable section
namespace QuantumSwitch.Paper.Exact

open QIT QuantumSwitch.Circuit
open scoped Matrix Kronecker

variable {S : Type} [DecidableEq S] {T X Y : Register} {Ω : Finset S}

theorem trace_empty (c : Circuit (homPorts S T) X Y Ω)
    (hΩ : ∀ s, s ∉ Ω) (A : S → MatrixMap T T) (ρ : CMatrix X) :
    (c.run A ρ).trace = ρ.trace := by
  let I : S → MatrixMap T T := fun _ => (Channel.idChannel T).map
  rw [c.run_congr (B := I) (fun s hs => False.elim (hΩ s hs))]
  exact c.run_tp I (fun _ => (Channel.idChannel T).tracePreserving) ρ

theorem trace_ad_memory (D R : Register) (U V : CMatrix D)
    (h : Uᴴ * U = Vᴴ * V) (ρ : CMatrix (D.tensor R)) :
    (MatrixMap.kron (ad U) (Channel.idChannel R).map ρ).trace =
      (MatrixMap.kron (ad V) (Channel.idChannel R).map ρ).trace := by
  rw [kron_ad_id, kron_ad_id, ad_apply, ad_apply, Matrix.trace_mul_cycle,
    Matrix.trace_mul_cycle (_ ⊗ₖ _) ρ, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, h]

theorem trace_last (c : Circuit (homPorts S T) X Y Ω) (j : S)
    (hΩ : ∀ s ∈ Ω, s = j) (U V : S → CMatrix T)
    (h : (U j)ᴴ * U j = (V j)ᴴ * V j) (ρ : CMatrix X) :
    (c.run (fun s => ad (U s)) ρ).trace =
      (c.run (fun s => ad (V s)) ρ).trace := by
  induction c with
  | finish D => rfl
  | @query Y Ω t ht R next ih =>
    have et := hΩ t (Finset.mem_insert_self t Ω)
    subst t
    have h0 : ∀ s, s ∉ Ω := by
      intro s hs
      exact ht ((hΩ s (Finset.mem_insert_of_mem hs)) ▸ hs)
    rw [run, run, LinearMap.comp_apply, LinearMap.comp_apply,
      trace_empty next h0, trace_empty next h0]
    exact trace_ad_memory T R _ _ h _
  | branch M next ih =>
    rw [run, run, LinearMap.sum_apply, LinearMap.sum_apply, Matrix.trace_sum,
      Matrix.trace_sum]
    exact Finset.sum_congr rfl (fun k _ => ih k hΩ (M.op k ρ))

/-- The diagonal causal constraint for an arbitrary two-slot tree,
conditioned on the first name. -/
theorem trace_first_last (c : Circuit (homPorts S T) X Y Ω) (i j : S)
    (hΩ : ∀ s ∈ Ω, s = i ∨ s = j) (U V : S → CMatrix T)
    (hi : U i = V i) (hj : (U j)ᴴ * U j = (V j)ᴴ * V j) (ρ : CMatrix X) :
    (c.runFirst i (fun s => ad (U s)) ρ).trace =
      (c.runFirst i (fun s => ad (V s)) ρ).trace := by
  induction c with
  | finish D => rfl
  | @query Y Ω t ht R next ih =>
    rw [runFirst, runFirst]
    split
    · rename_i h
      subst t
      have h1 : ∀ s ∈ Ω, s = j := by
        intro s hs
        exact (hΩ s (Finset.mem_insert_of_mem hs)).resolve_left (fun e => ht (e ▸ hs))
      rw [run, run, LinearMap.comp_apply, LinearMap.comp_apply, hi]
      exact trace_last next j h1 U V hj _
    · rfl
  | branch M next ih =>
    rw [runFirst, runFirst, LinearMap.sum_apply, LinearMap.sum_apply, Matrix.trace_sum,
      Matrix.trace_sum]
    exact Finset.sum_congr rfl (fun k _ => ih k hΩ (M.op k ρ))

end QuantumSwitch.Paper.Exact
