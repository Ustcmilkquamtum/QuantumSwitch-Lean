import Accuracy.Allocation.Markov
import Accuracy.Allocation.Physical.Selected

/-! # Endpoint extraction for complete channel tests of all marked calls -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test

open Matrix QIT Function Lower
open Physical (selected onlyB)

variable {T : Register} {M N : ℕ} {ε : ℝ} {c : SwitchCircuit T M N}

private def watch (c : SwitchCircuit T M N) (A : Channel T T)
    (F : MatrixMap T.controlled T.controlled →ₗ[ℂ] ℂ) (f : Fin N → MatrixMap T T) :=
  F (c.run (Sum.elim (fun _ => A.map) f))

private theorem watch_along (A : Channel T T)
    (F : MatrixMap T.controlled T.controlled →ₗ[ℂ] ℂ) :
    Along Finset.univ (watch c A F) := by
  intro i _ R x y t
  let G : Slots M N → MatrixMap T T := Sum.elim (fun _ => A.map) R
  have he (X : MatrixMap T T) :
      Sum.elim (fun _ : Fin M => A.map) (update R i X) = update G (.inr i) X := by
    funext z
    rcases z with j|j
    · simp [G]
    · by_cases h : j = i <;> simp [h,G]
  simp only [watch,he]
  rw [c.run_update_add_smul (.inr i) (Finset.mem_univ _), map_add,map_smul,smul_eq_mul]

private theorem watch_marked (A D : Channel T T)
    (F : MatrixMap T.controlled T.controlled →ₗ[ℂ] ℂ) :
    marked Finset.univ (watch c A F) D.map (fun _ => (Channel.idChannel T).map) =
      F (selected c A.map D.map) := by
  rw [marked,selected,map_sum]
  refine Finset.sum_congr rfl fun i _ => congrArg F (c.run_congr ?_)
  rintro (j|j) _
  · rfl
  · by_cases h : j = i <;> simp [onlyB,h]

private theorem watch_affine (A D : Channel T T)
    (F : MatrixMap T.controlled T.controlled →ₗ[ℂ] ℂ) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    watch c A F (perturb Finset.univ (fun _ => (Channel.idChannel T).map)
      (D.map-(Channel.idChannel T).map) t) =
      F (c.output A (Paper.Exact.mix (Channel.idChannel T) D t ht)).map := by
  apply congrArg F
  apply c.run_congr
  rintro (j|j) _
  · rfl
  · simp only [perturb,Finset.mem_univ,ite_true, Sum.elim_inr]
    rfl

private theorem marked_scalar (hs : c.Simulates ε) (hN : 0 < N) (hε : 0 < ε)
    (A D : Channel T T) (F : MatrixMap T.controlled T.controlled →ₗ[ℂ] ℂ)
    (hf : ∀ G J : Channel T.controlled T.controlled, CompleteBound G J ε →
      ‖F (G.map - J.map)‖ ≤ 4*ε) :
    ‖F (selected c A.map D.map) - F (qSwitch A D).map -
      (((N:ℂ)-1) * F (qSwitch A (Channel.idChannel T)).map)‖ ≤
        (2*(N:ℝ)^2+N) * (4*ε) := by
  let I := Channel.idChannel T
  have hcard : 0 < (Finset.univ : Finset (Fin N)).card := by simpa using hN
  have ht (t : ℝ) (h : t ∈ Set.Icc 0 1) :
      ‖watch c A F (perturb Finset.univ (fun _ => I.map) (D.map-I.map) t) -
        (F (qSwitch A I).map + (t:ℂ) * (F (qSwitch A D).map - F (qSwitch A I).map))‖ ≤
        4*ε := by
    let B := Paper.Exact.mix I D t h
    have he := hf _ _ (hs A B)
    rw [map_sub,Paper.Exact.qSwitch_blend_right A I D B t rfl,Paper.Exact.blend,
      map_add,map_smul,smul_eq_mul,map_sub] at he
    rw [watch_affine A D F t h]
    exact he
  have hx := marked_bound (watch_along (c := c) A F) hcard
    (fun _ => I.map) I.map D.map (fun _ _ => rfl) (F (qSwitch A I).map)
    (F (qSwitch A D).map) (by positivity : 0 < 4*ε) ht
  simpa only [I,watch_marked,Finset.card_univ,Fintype.card_fin] using hx

/-- A.S3.2. The projected output of the single-slot sum differs from
the indicated ideal linear combination by the endpoint Markov bound. -/
theorem marked_close {Y : Type} [Fintype Y] [DecidableEq Y]
    (hs : c.Simulates ε) (hN : 0 < N) (hε : 0 < ε) (A D : Channel T T)
    (F : MatrixMap T.controlled T.controlled →ₗ[ℂ] CMatrix Y)
    (hf : ∀ G J : Channel T.controlled T.controlled, CompleteBound G J ε →
      traceNorm (F (G.map - J.map)) ≤ 4*ε) :
    traceNorm (F (selected c A.map D.map) - F (qSwitch A D).map -
      (((N:ℂ)-1) • F (qSwitch A (Channel.idChannel T)).map)) ≤
        (2*(N:ℝ)^2+N) * (4*ε) := by
  let X := F (selected c A.map D.map) - F (qSwitch A D).map -
      (((N:ℂ)-1) • F (qSwitch A (Channel.idChannel T)).map)
  obtain ⟨U,hU⟩ := traceNorm_variational_exists_unitary_abs_trace X
  let L : CMatrix Y →ₗ[ℂ] ℂ :=
    { toFun := fun M => (M * U.val).trace
      map_add' := by intro M N; rw [Matrix.add_mul,Matrix.trace_add]
      map_smul' := by intro z M; simp }
  have hl (G J : Channel T.controlled T.controlled) (h : CompleteBound G J ε) :
      ‖(L.comp F) (G.map - J.map)‖ ≤ 4*ε :=
    (traceNorm_variational_unitary_abs_trace_le _ U).trans (hf G J h)
  change traceNorm X ≤ _
  rw [← hU]
  change ‖L X‖ ≤ _
  unfold X
  rw [map_sub,map_sub,map_smul,smul_eq_mul]
  exact marked_scalar hs hN hε A D (L.comp F) hl

end QuantumSwitch.Accuracy.Allocation.Test
