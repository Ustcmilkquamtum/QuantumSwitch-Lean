import QuantumSwitch.Stinespring.Port.Sine.Average

/-!
# A single sector with the required fidelity

A zero-mass sector contributes zero to the incidence sum. Hence a finite
average guarantees a positive-mass sector attaining the average or better.
Only this sector is normalized, before the unknown channel is chosen.
-/

namespace QuantumSwitch.Port.Sine

open Young Finset Real
open scoped Classical

noncomputable section

variable {d L n : ℕ} {w : YoungDiagram → ℝ} {ε : ℝ}

theorem mass_nonneg (n : ℕ) (w : YoungDiagram → ℝ) : 0 ≤ mass n w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem score_zero (d : ℕ) (h : mass n w = 0) : score d n w = 0 := by
  have hw (ν : YoungDiagram) (hν : ν ∈ shapes (n+1)) : w ν = 0 := by
    have he : w ν ^ 2 ≤ mass n w :=
      Finset.single_le_sum (f := fun ν => w ν ^ 2) (fun _ _ => sq_nonneg _) hν
    nlinarith
  have hz (μ : YoungDiagram) : children n w μ = 0 :=
    Finset.sum_eq_zero fun ν hν => by simp [hw ν hν]
  simp [score, hz]

theorem choose_sector (hm : ∑ n ∈ range (budget d L), mass n w = 1)
    (hs : 1 - ε ≤ ∑ n ∈ range (budget d L), score d n w) :
    ∃ n ∈ range (budget d L), 0 < mass n w ∧ 1 - ε ≤ score d n w / mass n w := by
  have hex : ∃ n ∈ range (budget d L), 0 < mass n w := by
    by_contra! hn
    have he : (∑ n ∈ range (budget d L), mass n w) ≤ 0 := Finset.sum_nonpos hn
    linarith
  by_contra! hn
  have hlt (n : ℕ) (h : n ∈ range (budget d L)) (hp : 0 < mass n w) :
      score d n w < (1 - ε) * mass n w := (div_lt_iff₀ hp).mp (hn n h hp)
  have hle (n : ℕ) (h : n ∈ range (budget d L)) : score d n w ≤ (1 - ε) * mass n w := by
    rcases (mass_nonneg n w).eq_or_lt with hz|hp
    · rw [score_zero d hz.symm, ← hz, mul_zero]
    exact (hlt n h hp).le
  obtain ⟨n,h,hp⟩ := hex
  have ht := Finset.sum_lt_sum hle ⟨n,h,hlt n h hp⟩
  rw [← Finset.mul_sum, hm, mul_one] at ht
  exact ht.not_ge hs

def normalize (n : ℕ) (w : YoungDiagram → ℝ) (μ : YoungDiagram) := w μ / √(mass n w)

theorem mass_normalize (h : 0 < mass n w) : mass n (normalize n w) = 1 := by
  calc
    _ = (∑ ν ∈ shapes (n+1), w ν ^ 2) / mass n w := by
      rw [mass]
      simp only [normalize, div_pow, Real.sq_sqrt (mass_nonneg n w), Finset.sum_div]
    _ = 1 := div_self h.ne'

theorem score_normalize (d n : ℕ) (w : YoungDiagram → ℝ) :
    score d n (normalize n w) = score d n w / mass n w := by
  have he (μ : YoungDiagram) :
      children n (normalize n w) μ = children n w μ / √(mass n w) := by
    simp only [children, normalize, Finset.sum_div, ite_div, zero_div]
  simp only [score, he, div_pow, Real.sq_sqrt (mass_nonneg n w), ← Finset.sum_div,
    mul_div_assoc]

theorem angle_small (hε : 0 < ε) :
    angle ⌈π / √ε⌉₊ ≤ √ε := by
  have he : 0 < √ε := by positivity
  have hp := (div_le_iff₀ he).mp (Nat.le_ceil (π / √ε))
  rw [angle, div_le_iff₀ (by positivity)]
  nlinarith

theorem error_small (hd : 0 < d) (hε : 0 < ε) :
    ((d - 1 : ℝ) / d) * sin (angle ⌈π / √ε⌉₊) ^ 2 ≤ ε := by
  have hd' : 0 < (d : ℝ) := by positivity
  have hc : (d - 1 : ℝ) / d ≤ 1 := (div_le_iff₀ hd').mpr (by linarith)
  apply le_trans (mul_le_of_le_one_left (sq_nonneg _) hc)
  have ha := angle_small hε
  have hb : |sin (angle ⌈π / √ε⌉₊)| ≤ |angle ⌈π / √ε⌉₊| := Real.abs_sin_le_abs
  rw [abs_of_pos (angle_pos _)] at hb
  calc
    _ = |sin (angle ⌈π / √ε⌉₊)| ^ 2 := (sq_abs _).symm
    _ ≤ √ε ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hb.trans ha) _
    _ = _ := Real.sq_sqrt hε.le

theorem profile_exists (hd : 0 < d) (hε : 0 < ε) :
    ∃ (n : ℕ) (w : YoungDiagram → ℝ), n + 1 ≤ budget d ⌈π / √ε⌉₊ ∧
      (∀ μ, 0 ≤ w μ) ∧ (∀ μ, w μ ≠ 0 → μ.colLen 0 ≤ d) ∧
      mass n w = 1 ∧ 1 - score d n w ≤ ε := by
  let L := ⌈π / √ε⌉₊
  have hL : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have hs : 1 - ε ≤ ∑ n ∈ range (budget d L), score d n (weight d L) := by
    rw [sum_score hd hL]
    exact sub_le_sub_left (error_small hd hε) 1
  obtain ⟨n,hn,hp,hq⟩ := choose_sector (sum_mass hd hL) hs
  refine ⟨n,normalize n (weight d L),Finset.mem_range.mp hn,?_,?_,mass_normalize hp,?_⟩
  · intro μ
    exact div_nonneg (weight_nonneg _ _ _) (Real.sqrt_nonneg _)
  · intro μ hμ
    exact weight_height (d := d) (L := L) (μ := μ) (fun h => hμ (by simp [normalize, h]))
  rw [score_normalize]
  linarith

end

end QuantumSwitch.Port.Sine
