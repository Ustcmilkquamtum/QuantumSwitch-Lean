import QuantumSwitch.Circuits.Named.Late

/-!
# Moving between the staged grammar and a single intervention name

The pre-handoff inventory always contains the intervention. Querying
that particular name produces an ordinary post-handoff continuation.
-/

open QIT
noncomputable section
namespace QuantumSwitch.Intervention

open Circuit Function

variable {S : Type} [DecidableEq S] {p : S → Ports}
variable {T W X : Register} {Ω : Finset S} {Δ Δ' : Finset (Option S)}

def Staged (c : Provider p T W X Ω) (b : Circuit (ports p T W) X W Δ) : Prop :=
  ∀ (A : Filling p) (R P : Register) (M : MatrixMap (W × R) (T × P))
    (r s : R) (u v : P), b.run (plug A (block M r s u v)) =
      block (c.linear A R P M) r s u v

theorem Staged.cast {c : Provider p T W X Ω} {b : Circuit (ports p T W) X W Δ}
    (h : Staged c b) (e : Δ = Δ') : Staged c (b.castSlots e) := by
  subst Δ'
  exact h

theorem Staged.query (s : S) (h : s ∉ Ω) (h' : some s ∉ Δ) (H : Register)
    {next : Provider p T W ((p s).output.tensor H) Ω}
    {b : Circuit (ports p T W) ((p s).output.tensor H) W Δ} (he : Staged next b) :
    Staged (Provider.query s h H next) (Circuit.query (some s) h' H b) := by
  intro A R P M x y u v
  rw [Provider.linear, block_pre]
  exact congrArg (fun L : MatrixMap ((p s).output × H) W => L.comp (extend H (A s)))
    (he A R P M x y u v)

theorem Staged.branch {ι : Type} [Fintype ι] {Z : ι → Register}
    (N : Instrument X Z) {c : ∀ i, Provider p T W (Z i) Ω}
    {b : ∀ i, Circuit (ports p T W) (Z i) W Δ} (h : ∀ i, Staged (c i) (b i)) :
    Staged (Provider.branch N c) (Circuit.branch N b) := by
  intro A R P M x y u v
  rw [run, Provider.linear, block_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [block_pre, h i A R P M x y u v]

theorem Staged.handoff (hn : none ∉ Δ) (H : Register) (D : Channel X (W × H))
    {next : Circuit p (T.tensor H) W Ω}
    {b : Circuit (ports p T W) (T.tensor H) W Δ} (he : Late next b) :
    Staged (Provider.handoff H D next)
      ((Circuit.query (p := ports p T W) none hn H b).pre (X := X) D) := by
  intro A R P M x y u v
  have e := run_pre (X := X) (Circuit.query (p := ports p T W) none hn H b) D
    (plug A (block M x y u v))
  refine e.trans ?_
  rw [Provider.linear, block_pre, block_post, block_intervene]
  exact congrArg (fun L : MatrixMap (T × H) W =>
    (L.comp (extend H (block M x y u v))).comp D.map) (he A (block M x y u v))

theorem Staged.identity (hn : none ∉ Δ) (H : Register)
    {next : Circuit p (T.tensor H) W Ω}
    {b : Circuit (ports p T W) (T.tensor H) W Δ} (he : Late next b) :
    Staged (Provider.handoff (X := W.tensor H) H (Channel.idChannel _) next)
      (Circuit.query (p := ports p T W) none hn H b) := by
  intro A R P M x y u v
  rw [Provider.linear, block_pre, Circuit.right_id, block_post, block_intervene]
  exact congrArg (fun L : MatrixMap (T × H) W =>
    L.comp (extend H (block M x y u v))) (he A (block M x y u v))

theorem compile (c : Provider p T W X Ω) :
    ∃ b : Circuit (ports p T W) X W Ω.insertNone, Staged c b := by
  induction c with
  | handoff H D next =>
    obtain ⟨b,hb⟩ := lift_late T W next
    rw [all_none]
    exact ⟨_, Staged.handoff (by simp) H D hb⟩
  | query s hs H next ih =>
    obtain ⟨b,hb⟩ := ih
    rw [all_insert]
    exact ⟨_, Staged.query s hs (by simpa using hs) H hb⟩
  | branch M next ih =>
    choose b hb using ih
    exact ⟨_, Staged.branch M hb⟩

private theorem decode_aux {Y : Register} (b : Circuit (ports p T W) X Y Δ)
    (h : none ∈ Δ) (e : Y = W) :
    ∃ c : Provider p T W X Δ.eraseNone, Staged c (e ▸ b) := by
  induction b with
  | finish => simp at h
  | @query Y Δ s hs H next ih =>
    subst Y
    cases s with
    | none =>
      obtain ⟨c,hc⟩ := recover_late next hs
      rw [drop_none]
      exact ⟨_, Staged.identity hs H hc⟩
    | some s =>
      obtain ⟨c,hc⟩ := ih (by simpa using h) rfl
      rw [drop_insert]
      exact ⟨_, Staged.query s (by simpa using hs) hs H hc⟩
  | @branch X Y Δ ι _ Z M next ih =>
    subst Y
    choose c hc using fun i => ih i h rfl
    exact ⟨_, Staged.branch M hc⟩

theorem decode (b : Circuit (ports p T W) X W Δ) (h : none ∈ Δ) :
    ∃ c : Provider p T W X Δ.eraseNone, Staged c b := decode_aux b h rfl

end QuantumSwitch.Intervention
