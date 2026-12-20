import Accuracy.Lower.FlagWindow.Mask

/-!
# Support of the actual clean positions in a flag slice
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

variable {n : ℕ} {T X Y : Register} {R E Z D : Type} [DecidableEq D]
    {c : Comb T X Y n} (active : Finset (Fin n)) (clean : D) (ω : Fin n → D)

def positions := active.filter fun i => ω i = clean

def list : Fin (positions active clean ω).card ↪o Fin n :=
  (positions active clean ω).orderEmbOfFin rfl

theorem list_mem (i : Fin (positions active clean ω).card) :
    list active clean ω i ∈ active ∧ ω (list active clean ω i) = clean :=
  Finset.mem_filter.mp ((positions active clean ω).orderEmbOfFin_mem rfl i)

variable [Fintype E] [DecidableEq E] [DecidableEq Z]
    {b : Base T E n} {v : Space c E Z → ℂ} (ι : R ↪ E) (flag : E → D)

omit [DecidableEq E] in
theorem active_nonzero (hv : v ∈ sector c Z (b.before 0)) (z : Space c E Z)
    (hz : v z ≠ 0) (i : Fin n) : b.family i (z.2.1 i) ≠ 0 := by
  intro he
  apply hz
  clear hz
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨F,hF,u,x,rfl⟩ := hv
    have hh : F i (z.2.1 i) = 0 := by rw [hF _ (Nat.zero_le _),he]
    simp [atom,lines_zero (c := c) F i z.2.1 z.2.2.1 hh]
  | zero => rfl
  | add x y _ _ hx hy => simp [hx,hy]
  | smul a x _ hx => simp [hx]

def Exact (b : Base T E n) : Prop :=
  ∀ i ∈ active, ∀ e, flag e = clean → b.family i e ≠ 0 → ∃ j, e = ι j

omit [DecidableEq E] in
theorem support (hv : v ∈ sector c Z (b.before 0)) (hx : Exact active clean ι flag b) :
    Supported c ι (list active clean ω) (mask c flag ω v) := by
  intro z hz
  obtain ⟨hf,he⟩ := mask_nonzero c flag ω hz
  have hh (i : Fin (positions active clean ω).card) :
      ∃ j, z.2.1 (list active clean ω i) = ι j := by
    obtain ⟨hi,ho⟩ := list_mem active clean ω i
    exact hx _ hi _ ((congrFun hf _).trans ho) (active_nonzero hv z he _)
  choose a ha using hh
  exact ⟨a,funext ha⟩

end

end QuantumSwitch.Accuracy.Lower.FlagWindow
