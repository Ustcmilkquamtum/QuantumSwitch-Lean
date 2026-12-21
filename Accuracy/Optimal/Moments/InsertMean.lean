import Accuracy.Optimal.Moments.JointFlow

/-! # Diagonal symbol insertions as bounded letter products -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

variable {C : Couple k H} {c₀ e₀ : Bit} {hl : 1 ≤ ℓ}
  {M : CMatrix (Data k) → CMatrix H} {E : CMatrix (Data k) → CMatrix X}

omit [Fintype H] [DecidableEq H] in
theorem decorate_tile (E : CMatrix (Data k) → CMatrix X) (M : CMatrix (Data k) → CMatrix H)
    (c : Bit) (i j : Fin k) :
    tile (Y := more k X) (X := more k X) (MeanK (combined (decorate c E) M)) i j =
      MeanK (fun K => K (c,i) (c,j) • combined (duplicate E) M K) := by
  ext
  simp [tile,MeanK,meanMat,combined,decorate,duplicate,corner,mul_assoc]

omit [DecidableEq H] in
theorem extra_tile_mul (T : Op H X X) (R : Op H (more k X) (more k X)) (i j : Fin k) :
    tile (X := X) (Y := X) (extra k T * R) i j = T * tile R i j := by
  rw [tile_mul (Y := X),Finset.sum_eq_single i]
  · simp [tile_extra]
  · intro b _ h; simp [tile_extra,Ne.symm h]
  · simp

structure Priced (C : Couple k H) (hl : 1 ≤ ℓ) (c : Bit) (n : ℕ)
    (M : CMatrix (Data k) → CMatrix H) (E : CMatrix (Data k) → CMatrix X) : Prop
    extends Decoration c n E where
  price : Product (C.alphabet hl) (X := X) (Y := X) n (insertPrice k ℓ ^n) (MeanK (combined E M))

theorem SymbolLaw.simple (h : SymbolLaw C M) (hl : 1 ≤ ℓ) (c : Bit) (X : Register) :
    Priced (X := X) C hl c 0 M (fun _ => 1) := by
  refine ⟨bare _ _,?_⟩
  have ht : MeanK (combined (X := X) (fun _ => 1) M) = 1 := by
    have hi : Expect (M ∘ collectiveK) 1 := ⟨h.poly.int,h.exactMean⟩
    simpa only [Matrix.one_kronecker_one] using! (hi.left (Y := X)).mean
  rw [ht,pow_zero]
  exact Product.id _

theorem Priced.next (he : Priced C hl c₀ n M E) (h : SymbolLaw C M) (hn : n ≤ k) :
    Priced C hl c₀ (n+1) M (decorate c₀ E) := by
  refine ⟨he.toDecoration.next,?_⟩
  obtain ⟨J,hJ,hd⟩ := he.active
  have hu : MeanK (combined (decorate c₀ E) M) =
      extra k (X := more k X) (Y := more k X) (MeanK (combined (duplicate E) M)) *
        insertion C X c₀ J := by
    apply tile_ext (X := more k X) (Y := more k X)
    intro i j
    rw [extra_tile_mul,decorate_tile,duplicate_mean c₀ J hd h he.poly]
  rw [hu,duplicate_extra,pow_succ]
  exact he.price.amplify.amplify.mul (insertion_price C X c₀ J hl hn hJ)

end QuantumSwitch.Accuracy.Optimal.Moments
