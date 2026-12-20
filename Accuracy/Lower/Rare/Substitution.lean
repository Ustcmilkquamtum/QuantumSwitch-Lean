import Accuracy.Lower.Rare.Mixed
import Accuracy.Lower.Rare.Extraction

/-!
# Replacing two clean outcomes in a physical amplitude

At an opening the inserted matrix unit is an actual replacement Kraus
operator times a known scalar. Both the label gate and the amplitude
for activation remain present.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT Function
open QuantumSwitch.Accuracy.Lower.Frame (Pair bell slotMap)
open QuantumSwitch.Paper.Lower.Pattern (pair pair_swap pair_other pair_right unitSlot scale_pair)
open scoped Kronecker

variable {k n r : ℕ} [NeZero k]

def replacement (a : Variable k r) : Emission k := (replace,a.2,a.1.1)

def rate (η : Probability) : ℝ := (1-η.p)/η.p

def multiplier (k : ℕ) (η : Probability) : ℂ :=
  (η.a : ℂ) / (η.root * bell k)

theorem bell_ne : bell k ≠ 0 := by
  unfold bell
  have hk : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hk).ne')

theorem root_ne {η : Probability} (hη : 0 < η.p) : (η.root:ℂ) ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hη).ne'

theorem entry_match (N : Noise k r) (P : Probability) (W : Columns k r) (hw : Wᴴ * W = 1)
    (l : Bit) (a : Variable k r) (hη : 0 < N.η.p) :
    entryGate P N l a (N.embedding a.1.2) =
      multiplier k N.η • (N.branches W hw).kraus P l (replacement a) := by
  change liftGate P N l (unitSlot N.embedding a (N.embedding a.1.2)) =
    multiplier k N.η • gate P l true (N.operation W (replace,a.2,a.1.1))
  rw [unitSlot,ite_eq_left rfl,liftGate,N.replace_op,gate_tensor,gate_tensor]
  simp only [Matrix.kronecker_smul,smul_smul]
  rw [multiplier,div_mul_cancel₀ _ (mul_ne_zero (root_ne hη) bell_ne)]

theorem entry_missing (N : Noise k r) (P : Probability) (l : Bit) (a : Variable k r)
    (e : Emission k) (h : e ≠ N.embedding a.1.2) : entryGate P N l a e = 0 := by
  simp [entryGate,liftGate,unitSlot,h,gate_tensor]

theorem activation_ratio [NeZero r] (η : Probability) (hη : 0 < η.p) :
    Haar.factor (Fin k) (Fin r) * Haar.invSquare (dims k r) * multiplier k η ^ 2 =
      (r:ℂ)⁻¹ * (((rate η:ℝ) : ℂ) * bell k ^ 3) := by
  have h : (bell k : ℂ)^2 = (k:ℂ)⁻¹ := by
    simp only [bell,inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  have hf : Haar.factor (Fin k) (Fin r) = r * bell k := by
    simp [Haar.factor,bell,div_eq_mul_inv]
  have hi : Haar.invSquare (dims k r) = 1/((k:ℂ)*r)^2 := by
    simp [Haar.invSquare,dims]
  have hk : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hr : (r:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  rw [hf,hi,multiplier,div_pow,mul_pow (η.root:ℂ),← Complex.ofReal_pow,
    η.a_sq,← Complex.ofReal_pow,η.root_sq,h,rate,pow_succ (bell k) 2,h]
  push_cast
  have hn : (η.p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  field_simp

namespace Experiment

variable (G : Experiment k r n) (C : Protocol k n) (z : Log C) (a d : Variable k r)
    {s t : Fin n}

theorem actual_pair (hs : s ≠ t) (e f : Emission k) :
    G.actual C (pair s t z.1 e f,z.2) =
      C.amp (pair s t (fun j => G.run.family j (z.1 j))
        (G.run.family s e) (G.run.family t f)) z.2 := by
  rw [actual,physical,Frame.lines]
  congr 2
  funext j
  by_cases hj : j = s
  · subst j
    simp
  by_cases ht : j = t
  · subst j
    simp only [pair_right hs]
  simp only [pair_other hj ht]

theorem inserted_zero (hst : s ≠ t)
    (h : ¬ (z.1 s = G.N.embedding a.1.2 ∧ z.1 t = G.N.embedding d.1.2)) :
    G.inserted C z a d s t = 0 := by
  let U := fun j => G.run.family j (z.1 j)
  by_cases hs : z.1 s = G.N.embedding a.1.2
  · have ht := fun he => h ⟨hs,he⟩
    rw [inserted,entry_missing _ _ _ _ _ ht,pair_swap hst]
    exact map_zero (slotMap C (update U s (entryGate G.P G.N 0 a (z.1 s))) t z.2)
  rw [inserted,entry_missing _ _ _ _ _ hs]
  exact map_zero (slotMap C (update U t (entryGate G.P G.N 1 d (z.1 t))) s z.2)

theorem inserted_match (hη : 0 < G.N.η.p) (hs : s ∈ G.D) (ht : t ∈ G.Dᶜ)
    (ha : z.1 s = G.N.embedding a.1.2) (hd : z.1 t = G.N.embedding d.1.2) :
    G.inserted C z a d s t = multiplier k G.N.η ^ 2 •
      G.actual C (pair s t z.1 (replacement a) (replacement d),z.2) := by
  have hst : s ≠ t := fun he => Finset.mem_compl.mp ht (he ▸ hs)
  rw [G.actual_pair C z hst,inserted,ha,hd,
    G.family (l := 0) (s := s) hs,G.family (l := 1) (s := t) ht,
    channel,channel,entry_match _ _ _ _ _ _ hη,entry_match _ _ _ _ _ _ hη]
  exact scale_pair (L := .dim 2) C hst _ _ _ _ _

end Experiment
end QuantumSwitch.Accuracy.Lower.Rare
