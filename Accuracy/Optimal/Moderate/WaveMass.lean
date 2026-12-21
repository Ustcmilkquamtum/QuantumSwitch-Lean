import Accuracy.Optimal.Moderate.WaveLayout

/-! # First-row losses of exposed circuit outputs -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

variable {n k : ℕ} {G H : Type}

theorem half_shuffle (x : Site n → Fin k) (a b : Fin n) :
    atPair (x ∘ swap (half a) (half b)) = shuffle false (swap a b) (atPair x) := by
  have hh (i : Fin n) : swap (half a) (half b) (half i) = half (swap a b i) := by
    by_cases hi : i = a
    · subst i; simp
    by_cases hj : i = b
    · subst i; simp
    rw [swap_apply_of_ne_of_ne (by simp [half,hi]) (by simp [half,hj]),
      swap_apply_of_ne_of_ne hi hj]
  funext i
  have hs : swap (half a) (half b) (stored i) = stored i :=
    swap_apply_of_ne_of_ne (by simp [stored,half]) (by simp [stored,half])
  simp [atPair,shuffle,hh,hs]

theorem some_shuffle (x : Option (Fin n) → Pair k) (a b : Fin n) :
    (x ∘ swap (some a) (some b)) ∘ some = shuffle true (swap a b) (x ∘ some) := by
  funext i
  by_cases hi : i = a
  · subst i; simp [shuffle]
  by_cases hj : i = b
  · subst i; simp [shuffle]
  simp [shuffle,swap_apply_of_ne_of_ne hi hj,
    swap_apply_of_ne_of_ne (show some i ≠ some a by simp [hi]) (show some i ≠ some b by simp [hj])]

variable [Fintype G] [DecidableEq G]

theorem y_ports (e : G ≃ Pair k × H) (I : Finset (Fin n)) :
    Transports (inside I).toEmbedding (ports (ys I)) false (wave e).toLinearMap := by
  intro i j u
  funext ⟨x,z⟩
  let a := inside I i
  let b := inside I j
  have hr : swap (half a) (half b) ref = ref :=
    swap_apply_of_ne_of_ne (by simp [half,ref]) (by simp [half,ref])
  have ht : swap (half a) (half b) target = target :=
    swap_apply_of_ne_of_ne (by simp [half,target]) (by simp [half,target])
  simp only [LinearEquiv.coe_coe,ports_swap,wave_apply,shuf_eval]
  change u (shuffle false (swap a b) (atPair x),_) =
    u (atPair (x ∘ swap (half a) (half b)),e.symm (((x ∘ swap (half a) (half b)) ref,
      (x ∘ swap (half a) (half b)) target),z))
  rw [half_shuffle,Function.comp_apply,hr,Function.comp_apply,ht]

theorem xy_ports (e : G ≃ Pair k × H) (I : Finset (Fin n)) :
    Transports (inside I).toEmbedding (ports (xy I)) true
      ((group 1).toLinearMap.comp (wave e).toLinearMap) := by
  intro i j u
  funext ⟨x,z⟩
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,ports_swap,wave_pair,shuf_eval]
  let a := inside I i
  let b := inside I j
  have hn : swap (some a) (some b) none = none :=
    swap_apply_of_ne_of_ne (by simp) (by simp)
  change u (shuffle true (swap a b) (x ∘ some),_) =
    u ((x ∘ swap (some a) (some b)) ∘ some, e.symm ((x ∘ swap (some a) (some b)) none,z))
  rw [some_shuffle,Function.comp_apply,hn]

variable [Fintype H] [NeZero k]

theorem wave_yLoss (e : G ≃ Pair k × H) {I J : Finset (Fin n)} (h : I ⊆ J)
    (r : ℕ) (u : Table n k G) : yLoss I r (wave e u) ≤ symMass false J (r+1) u :=
  (y_ports e I).subset (fun _ => (wave_weight _ _).le) (fun i => h (inside_mem I i)) r u

theorem wave_xyLoss (e : G ≃ Pair k × H) {I J : Finset (Fin n)} (h : I ⊆ J)
    (r : ℕ) (u : Table n k G) : xyLoss I r (wave e u) ≤ symMass true J (r+1) u := by
  rw [xyLoss_eq]
  exact (xy_ports e I).subset (fun _ => (Eq.trans (group_weight _ _) (wave_weight _ _)).le)
    (fun i => h (inside_mem I i)) r u


end QuantumSwitch.Accuracy.Optimal.Moderate
