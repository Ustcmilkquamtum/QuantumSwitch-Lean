import Accuracy.Optimal.Precision.Types

/-!
# Orthogonal visible sectors

A physical tag is conserved coherently. The middle sector carries the
basis frame on A and the link frame on B. The other three sectors
carry the answer frames on A, the non-star part of B and the star part.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}

def embed (a : Tag K) (b : Fin 4) (v : Data k → ℂ) : Port k K → ℂ :=
  fun y => if y.1 = a ∧ y.2.1 = b then v y.2.2 else 0

theorem embed_pair (a b : Tag K) (s t : Fin 4) (u v : Data k → ℂ) :
    overlap (embed a s u) (embed b t v) =
      if a = b ∧ s = t then overlap u v else 0 := by
  by_cases h : b = a <;> by_cases g : t = s <;>
    simp [overlap, embed, Fintype.sum_prod_type, ite_and, mul_ite, h, g] <;> grind

def axis (a : Tag K) (b : Fin 4) (V : Basis k) (c : Bit) (i : Fin k) : Port k K → ℂ :=
  embed a b (column V c i)

theorem axis_pair (a b : Tag K) (s t : Fin 4) (V W : Basis k) (c d : Bit) (i j : Fin k) :
    overlap (axis a s V c i) (axis b t W d j) =
      if a = b ∧ s = t then overlap (column V c i) (column W d j) else 0 :=
  embed_pair _ _ _ _ _ _

@[simp] theorem axis_same (a : Tag K) (s : Fin 4) (V : Basis k) (c d : Bit) (i j : Fin k) :
    overlap (axis a s V c i) (axis a s V d j) =
      if (c,i) = (d,j) then 1 else 0 := by
  simp [axis_pair, column_pair]

theorem axis_diff_tag {a b : Tag K} (h : a ≠ b) (s t : Fin 4)
    (V W : Basis k) (c d : Bit) (i j : Fin k) :
    overlap (axis a s V c i) (axis b t W d j) = 0 := by simp [axis_pair, h]

theorem axis_diff_stage (a b : Tag K) {s t : Fin 4} (h : s ≠ t)
    (V W : Basis k) (c d : Bit) (i j : Fin k) :
    overlap (axis a s V c i) (axis b t W d j) = 0 := by simp [axis_pair, h]

def stage (b : Bit) (s : Fin 4) : Fin 4 := if b = 0 then 1 else s

def screen (T : Links k K) (V : Basis k) (s : Fin 4) (u : Code k K)
    (i : Fin k) : Port k K → ℂ :=
  axis u.1 (stage u.2.1 s) (if u.2.1 = 0 then T u.1 else V) u.2.2.1 i

theorem screen_pair (T : Links k K) (V : Basis k) (s : Fin 4) (hs : s ≠ 1)
    (u v : Code k K) (i j : Fin k) :
    overlap (screen T V s u i) (screen T V s v j) =
      if u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2.1 = v.2.2.1 ∧ i = j then 1 else 0 := by
  rcases u with ⟨a,r,c,x⟩
  rcases v with ⟨b,t,d,y⟩
  by_cases h : a = b
  · subst b
    fin_cases r <;> fin_cases t <;>
      simp [screen, stage, axis_pair, hs, Ne.symm hs]
  · simp [screen, axis_pair, h]

def bright (F : Frames k K) (u : Code k K) : Port k K → ℂ :=
  if u.2.1 = 0 then 0 else axis u.1 3 F.U u.2.2.1 u.2.2.2

theorem bright_pair (F : Frames k K) (u v : Code k K) :
    overlap (bright F u) (bright F v) =
      if u = v ∧ u.2.1 = 1 then 1 else 0 := by
  rcases u with ⟨a,r,c,x⟩
  rcases v with ⟨b,t,d,y⟩
  fin_cases r <;> fin_cases t <;>
    simp [bright, axis_pair, column_pair, ite_and]

end QuantumSwitch.Accuracy.Optimal.Precision
