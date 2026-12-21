import Accuracy.Optimal.Moments.Contact

/-! # Exact recursion for off-diagonal powers in a single Gaussian measurement -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b t : ℝ}

variable {C : Couple k H} {c e : Bit} {l : ℕ} {hl : 1 ≤ ℓ}
  {M : CMatrix (Data k) → CMatrix H} {E : CMatrix (Data k) → CMatrix X}

theorem mean_marked (h : SymbolLaw C M) (he : Decoration c l E) (hne : c ≠ e)
    (m n : ℕ) (i j : Fin k) :
    MeanK (fun K => K (e,j) (c,i) • rawMoment C c e m n M E K) =
      MeanK (markedDiff C c e m n M E i j) := by
  rw [meanK_ibp (poly_raw c e m n he.poly h.poly) (marked_diff h he hne m n i j)]
  simp [delta,hne.symm]

theorem moment_step (h : SymbolLaw C M) (he : Decoration c l E) (hne : c ≠ e)
    (m n : ℕ) :
    let T := (C.side false).column X c e
    moment C c e m (n+1) M E =
      (m:ℂ) • (Tᴴ * (moment C c e (m-1) n M (decorate c E) * T)) +
      moment C c e m n M E * liftOp X (C.paired c e) := by
  dsimp only
  let T := (C.side false).column X c e
  let F := rawMoment C c e m n M E
  let G := rawMoment C c e (m-1) n M (decorate c E)
  have hf : PolyK F := poly_raw _ _ _ _ he.poly h.poly
  have hg : PolyK G := poly_raw _ _ _ _ he.next.poly h.poly
  let P (i j : Fin k) (K : CMatrix (Data k)) := K (e,j) (c,i) • F K
  have hp (i j : Fin k) : PolyK (P i j) := hf.smul (Algebraic.entry _ _)
  have ht : rawMoment C c e m (n+1) M E =
      fun K => foldAgainst (C.side false) c e (fun i j => P i j K) :=
    funext (raw_succ c e m n h)
  have hi : (fun i j => MeanK (P i j)) = fun i j => MeanK (markedDiff C c e m n M E i j) :=
    funext fun i => funext fun j => mean_marked h he hne m n i j
  rw [moment,ht,fold_mean _ _ _ P hp,hi,← fold_mean _ _ _ _ (poly_marked h he e m n)]
  simp_rw [contact]
  rw [meanK_add (((PolyK.const Tᴴ).mul (hg.mul (PolyK.const T))).smul (Algebraic.const (m:ℂ)))
      (hf.mul (PolyK.const _)),meanK_smul,meanK_left (hg.mul (PolyK.const T)),meanK_right hg,
      meanK_right hf]
  rfl

end QuantumSwitch.Accuracy.Optimal.Moments
