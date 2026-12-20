import Accuracy.Lower.Encoded.Strength

/-!
# Preparing and erasing the two internal subset amplitudes

The inactive label is decoded by a coherent projection onto its known
normalized vector. This leaves no private record of the input subset.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open Matrix QIT
open scoped ComplexConjugate

def onLabel : Label := (both,neither)
def offLabel : Label := (neither,neither)
def readLabel (l : Bit) : Label := flips (mark l true) onLabel

theorem read_on (l : Bit) : readLabel l ≠ onLabel := by fin_cases l <;> decide
theorem read_off (l : Bit) : readLabel l ≠ offLabel := by fin_cases l <;> decide
theorem on_off : onLabel ≠ offLabel := by decide

def twoLabel (x y : ℝ) (L : Label) : ℂ :=
  (if L = onLabel then (x:ℂ) else 0) + (if L = offLabel then (y:ℂ) else 0)

def activeAmp (P : Probability) (u : ℝ) := Real.sqrt (u / P.p)
def passiveAmp (P : Probability) (u : ℝ) := Real.sqrt (1-u / P.p)

def initial (P : Probability) (u : ℝ) := twoLabel (activeAmp P u) (passiveAmp P u)

def terminal (P : Probability) (l : Bit) (u : ℝ) : Bool → Label → ℂ
  | false => twoLabel (P.a * activeAmp P u / attenuation u) (passiveAmp P u / attenuation u)
  | true => fun L => if L = readLabel l then 1 else 0

def amplitude (u : ℝ) (b : Bool) := if b then Real.sqrt u else attenuation u

theorem two_dot (x y : ℝ) (f : Label → ℂ) :
    ∑ L, f L * twoLabel x y L = f onLabel * x + f offLabel * y := by
  simp only [twoLabel,mul_add,mul_ite,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

theorem norm_two (x y : ℝ) :
    ∑ L, conj (twoLabel x y L) * twoLabel x y L = ((x^2+y^2:ℝ):ℂ) := by
  rw [two_dot]
  simp [twoLabel,on_off,on_off.symm,sq]

variable {P : Probability} {u : ℝ}

theorem active_sq (hp : 0 < P.p) (hu : u ∈ Set.Icc 0 P.p) :
    activeAmp P u ^ 2 = u/P.p := Real.sq_sqrt (div_nonneg hu.1 hp.le)

theorem passive_sq (hp : 0 < P.p) (hu : u ∈ Set.Icc 0 P.p) :
    passiveAmp P u ^ 2 = 1-u/P.p :=
  Real.sq_sqrt (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa using hu.2)))

theorem norm_initial (hp : 0 < P.p) (hu : u ∈ Set.Icc 0 P.p) :
    ∑ L, conj (initial P u L) * initial P u L = 1 := by
  rw [initial,norm_two,active_sq hp hu,passive_sq hp hu,add_sub_cancel,Complex.ofReal_one]

theorem norm_terminal (hp : 0 < P.p) (hp' : P.p ≤ 1/4) (hu : u ∈ Set.Icc 0 P.p)
    (l : Bit) (a b : Bool) :
    ∑ L, conj (terminal P l u a L) * terminal P l u b L = if a = b then 1 else 0 := by
  cases a <;> cases b
  · have hx : 0 < 1-u := by linarith only [hp',hu.2]
    rw [terminal,norm_two,div_pow,div_pow,mul_pow,P.a_sq,active_sq hp hu,passive_sq hp hu,
      attenuation,Real.sq_sqrt hx.le,ite_eq_left rfl,← Complex.ofReal_one]
    congr 1
    field_simp
    ring
  · rw [Finset.sum_eq_single (readLabel l)]
    · simp [terminal,twoLabel,read_on,read_off]
    · intro L _ hL
      simp [terminal,hL]
    · simp
  · rw [Finset.sum_eq_single (readLabel l)]
    · simp [terminal,twoLabel,read_on,read_off]
    · intro L _ hL
      simp [terminal,hL]
    · simp
  · rw [Finset.sum_eq_single (readLabel l)]
    · simp [terminal]
    · intro L _ hL
      simp [terminal,hL]
    · simp

theorem step_label (hp : 0 < P.p) (hp' : P.p ≤ 1/4) (hu : u ∈ Set.Icc 0 P.p)
    (l : Bit) (b : Bool) (y : Label) :
    ∑ x, labelGate P l b y x * initial P u x =
      terminal P l u b y * (amplitude u b : ℂ) := by
  have h₀ : enabled l onLabel.1 = true := by fin_cases l <;> rfl
  have h₁ : enabled l offLabel.1 = false := by fin_cases l <;> rfl
  simp only [initial,twoLabel,mul_add,mul_ite,mul_zero,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,labelGate,Matrix.of_apply,h₀,h₁]
  cases b
  · have h₂ : flips (mark l false) onLabel = onLabel := by fin_cases l <;> rfl
    have h₃ : flips (mark l false) offLabel = offLabel := by fin_cases l <;> rfl
    have hn : (attenuation u : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (show 0 < 1-u by linarith only [hp',hu.2])).ne'
    simp only [h₂,h₃,Probability.amplitude,terminal,twoLabel,amplitude,ite_true,ite_false,
      Bool.false_eq_true,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_mul]
    by_cases h : y = onLabel <;> by_cases g : y = offLabel <;>
      simp [h,g,eq_comm,div_mul_cancel₀ _ hn,on_off.symm]
  · have hx : P.root * activeAmp P u = Real.sqrt u := by
      rw [Probability.root,activeAmp,← Real.sqrt_mul hp.le,mul_div_cancel₀ _ hp.ne']
    simp [Probability.amplitude,terminal,readLabel,amplitude,ite_mul,eq_comm,
      ← Complex.ofReal_mul,hx]
    change (if y = readLabel l then (Real.sqrt u:ℂ) else 0) =
      (if y = readLabel l then (1:ℂ) else 0) * Real.sqrt u
    by_cases h : y = readLabel l <;> simp [h]

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
