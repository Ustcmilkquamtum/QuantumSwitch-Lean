import Accuracy.Cut.Prune

/-!
# Replacing off-order branches of zero probability

The replacement is made in the syntax, once for every user input and
every filling. When the first forbidden prefix has zero total mass,
positivity forces every offending branch state to be zero. Consequently
the replacement is undetectable even with a reference.
-/

open QIT Matrix
open scoped ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Cut.Prune

open Circuit

variable {T X Y : Register} {S : Type} [DecidableEq S] {Ω : Finset S}

theorem repair [Nonempty T] (c : Circuit (homPorts S T) X Y Ω)
    (hy : Nonempty Y) (a : S → Bool) (free : Bool) :
    ∃ d : Circuit (homPorts S T) X Y Ω, order a free d ∧
      ∀ (A : Boxes (homPorts S T)) (ρ : CMatrix X), ρ.PosSemidef →
        0 ≤ mass c a free A ρ ∧
        (mass c a free A ρ = 0 →
          d.run (fun s => (A s).map) ρ = c.run (fun s => (A s).map) ρ) := by
  classical
  revert hy a free
  induction c with
  | finish D =>
    intro _ a f
    refine ⟨.finish D, ?_, fun A ρ _ => ⟨le_rfl, fun _ => rfl⟩⟩
    cases f <;> simp [order, Consecutive, Prescribed]
  | @query Y Δ s hs H next ih =>
    intro hy a f
    by_cases h : initial a f s s = true
    · obtain ⟨d,hd,he⟩ := ih hy (initial a f s) false
      refine ⟨.query s hs H d, ?_, fun A ρ hρ => ?_⟩
      · rw [order_query, ite_eq_left h]
        exact hd
      · simp only [mass, ite_eq_left h]
        exact he A _ (((A s).prod (Channel.idChannel H)).mapsPositive ρ hρ)
    by_cases hn : num a Δ = 0
    · refine ⟨.query s hs H next, ?_, fun A ρ hρ => ?_⟩
      · rw [order_query, ite_eq_right h]
        exact hn
      · simp [mass,h,hn]
    have hf : f = false := by
      cases f with
      | false => rfl
      | true => cases ha : a s <;> simp [initial,other,ha] at h
    let _ : Nonempty Y := hy
    obtain ⟨d,hd⟩ := fallback (T := T) (Y := Y) a (T.tensor H) (insert s Δ)
    refine ⟨d, by rw [hf]; exact hd, fun A ρ hρ => ?_⟩
    simp only [mass, ite_eq_right h, ite_eq_right hn]
    exact ⟨hρ.trace_nonneg,fun e => by rw [hρ.trace_eq_zero_iff.mp e, map_zero, map_zero]⟩
  | branch M next ih =>
    intro hy a f
    choose d hd he using fun i => ih i hy a f
    refine ⟨.branch M d,(order_branch _ _ _ _).mpr hd,fun A ρ hρ => ?_⟩
    have h i := he i A (M.op i ρ) (MatrixMap.isCompletelyPositive_mapsPositive _ (M.cp i) ρ hρ)
    rw [mass]
    refine ⟨Finset.sum_nonneg fun i _ => (h i).1, fun hz => ?_⟩
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (h i).1)).mp hz
    rw [run,run,LinearMap.sum_apply,LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i hi => (h i).2 (hzero i hi)

theorem ext_states {L K : MatrixMap X Y} (h : ∀ ρ : State X, L ρ.matrix = K ρ.matrix) :
    L = K := by
  have hp (ρ : CMatrix X) (hρ : ρ.PosSemidef) : L ρ = K ρ := by
    by_cases hz : ρ = 0
    · simp [hz]
    have ht := State.posSemidef_trace_pos_of_ne_zero hρ hz
    let σ := State.normalizePSD ρ hρ ht.ne'
    have he : (ρ.trace.re : ℂ) • σ.matrix = ρ := by
      rw [Complex.coe_smul]
      exact smul_inv_smul₀ ht.ne' ρ
    rw [← he,map_smul,map_smul,h]
  apply LinearMap.ext
  intro ρ
  ext i j
  let f : CMatrix X →ₗ[ℂ] ℂ :=
    { toFun := fun σ => L σ i j - K σ i j
      map_add' := by
        intro a b
        simp only [map_add, Matrix.add_apply]
        abel
      map_smul' := by
        intro z a
        simp only [map_smul,Matrix.smul_apply,RingHom.id_apply,smul_sub] }
  exact sub_eq_zero.mp (Instrument.zero_of_positive (X := X) f
    (fun σ hσ => sub_eq_zero.mpr (by rw [hp σ hσ])) ρ)

/-- The set of fillings to be simulated can be arbitrary. In particular
one may test just the repeated pairs A and B of the manuscripts. -/
theorem prune [Nonempty T] [Nonempty Y] {I : Type}
    (F : I → Boxes (homPorts S T)) (a : S → Bool) (free : Bool)
    (c : Circuit (homPorts S T) X Y Ω)
    (h : ∀ i (ρ : State X), mass c a free (F i) ρ.matrix = 0) :
    ∃ d : Circuit (homPorts S T) X Y Ω, order a free d ∧
      ∀ i, d.channel (F i) = c.channel (F i) := by
  obtain ⟨d,hd,he⟩ := repair c inferInstance a free
  refine ⟨d,hd,fun i => Wires.channel_eq_of_map_eq (ext_states (X := X) (Y := Y) ?_)⟩
  exact fun ρ => (he (F i) ρ.matrix ρ.pos).2 (h i ρ)

theorem switch [Nonempty T] {M N : ℕ} (a : Slots M N → Bool) (free : Bool)
    (c : SwitchCircuit T M N)
    (h : ∀ (A B : Channel T T) (ρ : State T.controlled),
      mass c a free (Sum.elim (fun _ => A) (fun _ => B)) ρ.matrix = 0) :
    ∃ d : SwitchCircuit T M N, order a free d ∧
      ∀ A B : Channel T T, d.output A B = c.output A B := by
  let F (x : Channel T T × Channel T T) : Boxes (homPorts (Slots M N) T) :=
    Sum.elim (fun _ => x.1) (fun _ => x.2)
  obtain ⟨d,hd,he⟩ := prune F a free c (fun x => h x.1 x.2)
  exact ⟨d,hd,fun A B => he (A,B)⟩

end QuantumSwitch.Accuracy.Cut.Prune
