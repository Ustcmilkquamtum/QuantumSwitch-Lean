import Accuracy.Lower.FlagWindow.YRead

/-!
# Products of Y contractions on an arbitrary chronological subset
-/

namespace QuantumSwitch.Accuracy.Lower.FlagWindow

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Environment
open QuantumSwitch.Young
open scoped Kronecker Matrix.Norms.L2Operator
open scoped ComplexConjugate

noncomputable section

variable {n s : ℕ} {T X Y : Register} {K D Z : Type}
  [DecidableEq D] [DecidableEq K] [DecidableEq Z]
  [Fintype K] [Fintype D] [Fintype Z] (r : D) (d : K) (u : K → ℂ)
  (c : Comb T X Y n)

def probes (v : Space c (D × K × K) Z → ℂ) :
    {m : ℕ} → (Fin m ↪o Fin n) → Space c (D × K × K) Z → ℂ
  | 0, _ => v
  | m+1, e => touch c (e (Fin.last m)) (probe r d u) (probes v (init e))

variable {b : Base T (D × K × K) n} {v : Space c (D × K × K) Z → ℂ}

theorem probes_before (p : Fin n) (e : Fin s ↪o Fin n)
    (he : ∀ i, e i < p) (hv : v ∈ sector c Z (b.before p.val)) :
    probes r d u c v e ∈ sector c Z (b.before p.val) := by
  induction s with
  | zero => exact hv
  | succ s ih =>
    rw [probes]
    exact Base.touch_before (he _) _ (ih (init e) (fun i => he i.castSucc))

theorem probes_le {a : ℝ} (e : Fin s ↪o Fin n)
    (he : ∀ i, YBound (T := T) r (b.family (e i)) a)
    (hu : weight u ≤ 1) (ha : 0 ≤ a) (hv : v ∈ sector c Z (b.before 0)) :
    weight (probes r d u c v e) ≤ (a / (Fintype.card K : ℝ))^s * weight v := by
  induction s with
  | zero => rw [probes,pow_zero,one_mul]
  | succ s ih =>
    rw [probes,pow_succ',mul_assoc]
    let p := e (Fin.last s)
    have hh : v ∈ sector c Z (b.before p.val) :=
      sector_mono (fun _ h j _ => h j (Nat.zero_le _)) hv
    have hl : ∀ i, init e i < p := fun i => e.strictMono i.castSucc_lt_last
    have hp := probes_before r d u c p (init e) hl hh
    exact (probe_step r d u (he (Fin.last s)) hu hp).trans
      (mul_le_mul_of_nonneg_left (ih (init e) (fun i => he i.castSucc)) (by positivity))

def auxiliary (v : Space c (D × K × K) Z → ℂ) :
    Space c (D × K) ((Z × Words n K) × Unit) → ℂ :=
  fun z => repack c v (z.1.1,z.2)

omit [DecidableEq D] [DecidableEq K] [DecidableEq Z] in
theorem auxiliary_weight (v : Space c (D × K × K) Z → ℂ) :
    weight (auxiliary c v) = weight v := by
  rw [weight,← Equiv.sum_comp (rearrange (E := D × K) (Z := Z × Words n K) (W := Unit) c).symm,
    Fintype.sum_prod_type]
  simp only [auxiliary,rearrange,Equiv.coe_fn_symm_mk,Fintype.sum_unique]
  exact repack_weight c v

theorem auxiliary_touch (p : Fin n) (v : Space c (D × K × K) Z → ℂ) (s : ℕ) :
    touch c p (readStep (replaceIndex r K) (r,d) (rowStep u s)) (auxiliary c v) =
      auxiliary c (touch c p (probe r d u) v) := by
  funext ⟨⟨⟨z,x⟩,w⟩,h,y⟩
  have he (i : K) :
      (fun j => ((update h p (r,i) j).1,x j,(update h p (r,i) j).2)) =
      update (fun j => ((h j).1,x j,(h j).2)) p (r,x p,i) := by
    funext j
    by_cases hj : j = p <;> simp [hj]
  rw [touch_read,auxiliary,repack_apply,probe_touch]
  cases w
  have hr (i : K) : replaceIndex r K i = (r,i) := rfl
  simp [auxiliary,repack_apply,hr,rowStep,he,Prod.ext_iff]

theorem contract_repack (v : Space c (D × K × K) Z → ℂ) (e : Fin s ↪o Fin n) :
    contract c (replaceIndex r K) e (r,d) (rowTest u s) (repack c v) =
      auxiliary c (probes r d u c v e) := by
  induction s with
  | zero =>
    funext ⟨⟨z,w⟩,x,y⟩
    rw [probes,rowTest,contract_initial,one_mul]; rfl
  | succ s ih =>
    change contract c _ _ _ (appendStep (rowTest u s) (rowStep u s)) _ = _
    rw [contract_next,ih (init e),auxiliary_touch,probes]

end

end QuantumSwitch.Accuracy.Lower.FlagWindow
